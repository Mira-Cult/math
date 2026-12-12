# Reproduce the order-24 count

The program [count_order24.py](count_order24.py) implements the finite orbit and arithmetic calculations in the [paper](../paper/paper.pdf). It uses only Python's standard library. There are no external inputs, generated tables, randomized choices, or floating-point operations.

From the note directory, run:

```sh
python3 code/count_order24.py
```

The full run was reproduced with Python 3.13.5. It completed in about 35 seconds in the authoring environment. Runtime depends on the host.

The final output includes

```text
centres exactly C2, C4, C6, C8: 3403607706035071753554129208298847823007 1374392942559 39800 14
Table 2 terms combined 2318640494742419998834
centre at least 3 2318640496116812941407
total 3403607706035071755872769704415660764414
```

The program reproduces the exact arithmetic in the paper. Its execution does not check the mathematical reductions, which are justified there.
