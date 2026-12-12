"""Integer masses. At t = q/d use q per free position and d per fixed one."""

from functools import cache


class Counting:
    def __init__(self, rate=None):
        if rate is None:
            self.q = self.d = 1
        else:
            self.q = int(rate.replace(".", ""))
            self.d = 10 ** len(rate.split(".")[1])

    @cache
    def free(self, width):
        return self.q**width

    def count(self, size, fixed, free=0):
        return size * self.d**fixed * self.free(free)
