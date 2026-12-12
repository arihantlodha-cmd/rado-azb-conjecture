import sys
from thresh import threshold
from rado import conj
pairs = [(7, 3), (8, 3), (10, 3), (11, 4), (13, 4), (13, 5), (14, 5)]
facts = {
  "c(1)=c(2)":        lambda a, b: dict(neqs=[(1, 2)]),
  "c(1)=c(ab-1)":     lambda a, b: dict(neqs=[(1, a*b - 1)]),
  "c(1)=c(ab^2)":     lambda a, b: dict(neqs=[(1, a*b*b)]),
  "c(b)!=c(1)":       lambda a, b: dict(eqs=[(1, b)]),
  "c(b)=c(2b)":       lambda a, b: dict(neqs=[(b, 2*b)]),
  "c(1)!=c(ab+1)":    lambda a, b: dict(eqs=[(1, a*b + 1)]),
  "c(b)!=c(ab+1)":    lambda a, b: dict(eqs=[(b, a*b + 1)]),
}
for name, f in facts.items():
    row = []
    for a, b in pairs:
        t = threshold(a, b, **f(a, b))
        row.append(f"({a},{b}):{t if t is None else conj(a,b)-t}")
    print(f"{name:16s} N - threshold: " + " ".join(row), flush=True)
