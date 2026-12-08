# Certified scalar projection of a bounded rational relaxation

For well-scoped rows and a bounded rational relaxation, the executable
`certifiedProjection` takes an integral objective normal and returns
exactly one of these outcomes:

1. The rational relaxation is empty; a Farkas closure is returned and
   accepted by the existing indexed proof checker.
2. The rational relaxation is nonempty but its closed objective range
   has no integer level; the procedure chooses the floor of the upper
   endpoint and returns a checked split with both rational children
   closed.
3. The integer objective levels form the returned closed interval.
   Every level in it, and only those levels, has a rational lift that
   the executable slice routine can produce.

The last outcome does not assert that the coordinates of the lift are
all integers. For example, x=1/2 gives no integer level for the objective
x, but gives the integer range [1,1] for 2x. The smoke module exercises
both objectives and a rationally inconsistent system; it does not prove
the general statements.

The Lean root theorem is `certifiedProjection_exact`. Its branch-local
certificate acceptance and exclusion of an invalid outcome were replayed
with leanchecker, with no added axioms or placeholders. Add the five new
Lean sources to the previously published certificate-source archive.
The result is a scalar projection interface, not a complete ILP solver
or a running-time theorem for graph burning.
