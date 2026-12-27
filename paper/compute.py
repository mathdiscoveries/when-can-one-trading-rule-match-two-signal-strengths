"""Check the sparse-word example by exact arithmetic."""

from fractions import Fraction

from ouropen_emit import Emitter

out = Emitter()
for k in range(1, 17):
    n = 2**(2*k)
    words = 2**(3*k)
    pairs = Fraction(n*(n-1), 2*words)
    out.check(f'visits-{k}', Fraction(n, words) == Fraction(1, 2**k))
    out.check(f'pairs-{k}', pairs == (2**k - Fraction(1, 2**k))/2)
out.save()
