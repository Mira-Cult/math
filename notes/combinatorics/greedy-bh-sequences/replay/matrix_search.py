"""Optional floating-point search. Run with one BLAS thread. See MATRIX_KISSING.md."""

import numpy as np


def trans(x):
    return x.swapaxes(-1, -2)


def iterate(x, mass, rho):
    # The average state gives the prior. Cut matrices use its eigenbasis.
    r = mass[:, None, None] * rho
    w, v = np.linalg.eigh(r.sum(axis=0))
    w = np.maximum(w, 1e-20)
    p = np.sqrt(w)
    u = (v / p).T @ np.cumsum(r, axis=0)[:-1] @ (v / p)
    u = (u + trans(u)) * 0.5
    d = 2 * (u * p) @ u / (p[:, None] + p)
    step = np.diff(x)[:, None, None]
    tail = np.cumsum(((np.eye(len(w)) - 2 * u) * step)[::-1], axis=0)
    h = np.sum(step * d, axis=0) + np.concatenate((tail[::-1], tail[:1] * 0))

    # Update states via matrix exponentials. Emphasize points least covered.
    vals, vec = np.linalg.eigh(np.diag(np.log(w)) - h)
    weights = np.exp(vals)
    z = weights.sum(axis=1)
    states = (vec * (weights / z[:, None])[:, None, :]) @ trans(vec)
    mass = mass * (z * np.exp(np.abs(x) / 2)) ** -1.8
    mass /= mass.sum()
    return mass, v @ states @ v.T, w, u


def main():
    x = np.linspace(-18, 18, 301)
    grid = np.linspace(-18, 18, 16)
    mass = np.exp(-0.45 * np.abs(x))
    mass /= mass.sum()
    a = np.exp(-(((x[:, None] - grid[None, :]) / 1.6) ** 2))
    a /= np.linalg.norm(a, axis=1)[:, None]
    rho = a[..., None] * a[:, None, :]
    for _ in range(1400):
        mass, rho, w, u = iterate(x, mass, rho)
    j = np.sign(np.sum(u * (np.eye(16) - u[::-1]), axis=0))[0]
    positive = (u[150:] + np.eye(16) - u[:150][::-1] * j * j[:, None]) * 0.5
    for row in [np.sqrt(w) * 10**6, np.log(w) * 10**6, j]:
        print(*np.rint(row).astype(int))
    for k in [*range(0, 150, 5), 149]:
        print(k, *np.rint(positive[k][np.triu_indices(16)] * 10000).astype(int))


if __name__ == "__main__":
    main()
