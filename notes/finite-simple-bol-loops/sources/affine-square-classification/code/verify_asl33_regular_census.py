#!/usr/bin/env python3
"""Exhaustive GL(3,3)-conjugacy census of regular subgroups of ASL(3,3).

Run with Python 3.9 or newer; no external packages are required. An affine
coordinate (a,b,c,x,y,z) represents the column-vector map v |-> A*v+t, with
A = [[1,a,b],[0,1,c],[0,0,1]] and t = (x,y,z), over F_3.

First enumerate order-3, -9 and -27 subgroups of P = F_3^3 : UT_3(3)
whose orbit map at 0 is injective. Only order-27 groups act regularly on
all of F_3^3. Every regular subgroup of ASL(3,3) is SL(3,3)-conjugate
into P. Then conjugate each surviving representative by every element of
GL(3,3), with no affine translations among the conjugators.
"""

from array import array
from collections import Counter
from itertools import product

FIELD = range(3)
POINT_COUNT = 27
SYLOW_ORDER = 729
GL_ORDER = 11232


def affine_product(left, right):
    """Return the composition left after right, in the six-coordinate model."""
    a, b, c, x, y, z = left
    d, e, f, u, v, w = right
    return (
        (a + d) % 3,
        (b + e + a * f) % 3,
        (c + f) % 3,
        (x + u + a * v + b * w) % 3,
        (y + v + c * w) % 3,
        (z + w) % 3,
    )


def make_sylow_tables():
    elements = list(product(FIELD, repeat=6))
    assert len(elements) == SYLOW_ORDER and elements[0] == (0,) * 6
    element_index = {element: index for index, element in enumerate(elements)}
    multiplication = [
        array("H", (element_index[affine_product(left, right)] for right in elements))
        for left in elements
    ]
    inverses = [row.index(0) for row in multiplication]
    return elements, multiplication, inverses


def enumerate_subgroups(elements, multiplication, inverses):
    """Build every order-3^k subgroup with injective orbit map at zero.

    For every normal index-three extension K of H, some g in K - H has
    g^3 in H and normalizes H, and K = H union H*g union H*g^2. Conversely
    these conditions give such an extension. Every subgroup of index three
    in a finite 3-group is normal, so the search reaches every subgroup.
    Injectivity of the orbit map is inherited by subgroups.
    """
    levels = [{(0,)}]
    translations = [element[3:] for element in elements]
    for old_size, expected in ((1, 243), (3, 567), (9, 189)):
        next_level = set()
        for subgroup in levels[-1]:
            members = set(subgroup)
            for element in range(1, SYLOW_ORDER):
                if element in members:
                    continue
                square = multiplication[element][element]
                if multiplication[square][element] not in members:
                    continue
                if any(
                    multiplication[multiplication[element][member]][inverses[element]]
                    not in members
                    for member in subgroup
                ):
                    continue
                extension = tuple(sorted(
                    list(subgroup)
                    + [multiplication[member][element] for member in subgroup]
                    + [multiplication[member][square] for member in subgroup]
                ))
                assert len(extension) == 3 * old_size
                assert len(set(extension)) == len(extension)
                image = {translations[member] for member in extension}
                if len(image) == len(extension):
                    next_level.add(extension)
        assert len(next_level) == expected
        levels.append(next_level)
        print(f"Order {3 * old_size}: {len(next_level)} subgroups with injective orbit map")
    return levels[-1]


def matrix_product(left, right):
    return tuple(
        sum(left[3 * row + k] * right[3 * k + column] for k in range(3)) % 3
        for row in range(3)
        for column in range(3)
    )


def matrix_vector_product(matrix, vector):
    return tuple(
        sum(matrix[3 * row + k] * vector[k] for k in range(3)) % 3
        for row in range(3)
    )


def matrix_inverse(matrix):
    """Invert a matrix by exact Gaussian elimination, or return None."""
    rows = [
        [matrix[3 * i + j] for j in range(3)] + [int(i == j) for j in range(3)]
        for i in range(3)
    ]
    for column in range(3):
        pivot = next((i for i in range(column, 3) if rows[i][column]), None)
        if pivot is None:
            return None
        rows[column], rows[pivot] = rows[pivot], rows[column]
        if rows[column][column] == 2:
            rows[column] = [(2 * value) % 3 for value in rows[column]]
        for row in range(3):
            if row == column:
                continue
            multiple = rows[row][column]
            rows[row] = [
                (value - multiple * pivot_value) % 3
                for value, pivot_value in zip(rows[row], rows[column])
            ]
    return tuple(rows[i][j + 3] for i in range(3) for j in range(3))


def all_linear_conjugators():
    matrices = []
    for matrix in product(FIELD, repeat=9):
        inverse = matrix_inverse(matrix)
        if inverse is not None:
            matrices.append((matrix, inverse))
    assert len(matrices) == GL_ORDER
    return matrices


def base_three_code(coordinates):
    value = 0
    for coordinate in coordinates:
        value = 3 * value + coordinate
    return value


def matrix_and_vector(element):
    a, b, c, x, y, z = element
    return (1, a, b, 0, 1, c, 0, 0, 1), (x, y, z)


def subgroup_key(affine_elements):
    return tuple(sorted(
        POINT_COUNT * base_three_code(matrix) + base_three_code(vector)
        for matrix, vector in affine_elements
    ))


def generated_subgroup(generators, multiplication):
    members = {0}
    pending = [0]
    while pending:
        member = pending.pop()
        for generator in generators:
            result = multiplication[member][generator]
            if result not in members:
                members.add(result)
                pending.append(result)
    return members


def subgroup_generators(subgroup, elements, multiplication):
    generators = []
    generated = {0}
    for element in subgroup:
        if element not in generated:
            generators.append(element)
            generated = generated_subgroup(generators, multiplication)
    assert generated == set(subgroup)
    return [elements[index] for index in generators]


def linear_orbit(affine_elements, conjugators):
    matrices = {matrix for matrix, vector in affine_elements}
    vectors = {vector for matrix, vector in affine_elements}
    orbit = set()
    for conjugator, inverse in conjugators:
        matrix_codes = {
            matrix: POINT_COUNT * base_three_code(
                matrix_product(matrix_product(conjugator, matrix), inverse)
            )
            for matrix in matrices
        }
        vector_codes = {
            vector: base_three_code(matrix_vector_product(conjugator, vector))
            for vector in vectors
        }
        orbit.add(tuple(sorted(
            matrix_codes[matrix] + vector_codes[vector]
            for matrix, vector in affine_elements
        )))
    return orbit


def census(subgroups, elements, multiplication, conjugators):
    affine_elements = [matrix_and_vector(element) for element in elements]
    remaining = {
        subgroup_key([affine_elements[index] for index in subgroup]): subgroup
        for subgroup in subgroups
    }
    assert len(remaining) == 189
    projection_distribution = Counter()
    for subgroup in subgroups:
        projection_distribution[len({elements[index][:3] for index in subgroup})] += 1
    assert projection_distribution == {1: 1, 3: 68, 9: 120}
    print(f"Linear projection sizes in the Sylow census: {sorted(projection_distribution.items())}")
    print(f"Linear conjugators: {len(conjugators)}")
    print("Columns: projection size, Sylow intersection size, GL orbit size, GL stabilizer size, generators")

    counts = Counter()
    intersection_total = 0
    while remaining:
        representative_key = min(remaining)
        subgroup = remaining[representative_key]
        representative = [affine_elements[index] for index in subgroup]
        orbit = linear_orbit(representative, conjugators)
        intersection = set(remaining).intersection(orbit)
        assert representative_key in intersection
        for key in intersection:
            del remaining[key]
        orbit_size = len(orbit)
        assert GL_ORDER % orbit_size == 0
        projection_size = len({matrix for matrix, vector in representative})
        counts[projection_size] += 1
        intersection_total += len(intersection)
        generators = subgroup_generators(subgroup, elements, multiplication)
        print(f"{projection_size:2} {len(intersection):3} {orbit_size:4} "
              f"{GL_ORDER // orbit_size:5}  {generators}")

    assert intersection_total == 189
    assert counts == {1: 1, 3: 3, 9: 8}
    assert sum(counts.values()) == 12
    assert sum(counts.values()) - counts[1] == 11
    print("Total GL(3,3)-orbits: 12; nontranslation orbits: 11")


def main():
    elements, multiplication, inverses = make_sylow_tables()
    subgroups = enumerate_subgroups(elements, multiplication, inverses)
    conjugators = all_linear_conjugators()
    census(subgroups, elements, multiplication, conjugators)


if __name__ == "__main__":
    main()
