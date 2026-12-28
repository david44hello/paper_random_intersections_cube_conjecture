# Guide to the midpoint proofs
<!-- version 3.00 Specify reflection invariance, the conditioning hypothesis and the coordinate restriction on linear predictors. -->

The theorem numbers refer to version 2 of the paper. The types and
definitions in `Midpoint/Statements.lean` give the precise hypotheses.
The comments in the library summarize the arguments and may omit
conditions that are written out in the corresponding declarations.

The proof of Lemma 3.2 uses a finite set of segments. It avoids the Hermite expansion in the paper
and the limit of finite Minkowski sums.

## Conventions

The logarithms are natural. For a body K in dimension n, write
G(K) = 2 log |K| − log det Cov(U_K) − n log 12, where U_K is the
uniform probability on K. In particular G of the cube is zero. The
deficit is 2G(K) minus the expected G of the intersection of the
two translates by the midpoint and its negative.

In the local result, the missing proportion is relative to the
minimum-volume enclosing parallelepiped. The theorem
`boxVolume_attained` in `OuterBox.lean` proves that the infimum is
attained for a body. In the cube estimates p = 1 − |K|/2ⁿ and
d = 1 − p. The quantity M is the integral of the sum of the
coordinate weights W over the missing set against uniform probability
on the entire cube. Bᵢ is the half-length of the i-th coordinate
section, equal to zero for an empty section. V is the sum of the
variances of Bᵢ under U_K. The quartiles in Section 9 of this guide
use uniform probability on the cube.

## 1. Select contact directions

`Midpoint/John.lean` puts a maximal centered ellipsoid into unit ball
coordinates. John's decomposition supplies spanning unit contact vectors.
Choose a basis v₁, …, vₙ among them. In these coordinates the body contains
the Euclidean unit ball and lies in the box given by |⟨vᵢ,x⟩| ≤ 1 for all i.
The linear map R with coordinates ⟨vᵢ,x⟩ takes this box onto the coordinate cube.

## 2. Construct the segments

Partition the Euclidean unit ball by the signs of the n coordinates of R x.
For each sign pattern σ take the integral of x over that part of the ball,
divided by c, where c is the integral over the entire ball of |⟨u,x⟩| for
any unit vector u. This positive number is independent of u by reflection.
Use the resulting vectors as the half-segments.

Every choice of signs f(σ) gives a sum z of signed half-segments. Its scalar
product with a unit vector u is bounded above by the integral of |⟨u,x⟩|
divided by c. Hence ‖z‖ ≤ 1. Choosing the i-th sign itself gives z = vᵢ.
These calculations are in `Moment.lean` and `Generators.lean`.

Suppose ‖z‖ = 1. Taking u = z forces equality in the integral. Thus the sign
f(σ) agrees with the sign of ⟨u,x⟩ almost everywhere on each chamber where
this scalar product is nonzero. Continuity gives the corresponding weak
inequality on that chamber's closure. There is an index i such that
⟨u,R⁻¹eᵢ⟩ is nonzero, since the vectors R⁻¹eᵢ span. The closure of each
chamber contains the ray in the direction of R⁻¹eᵢ with the chamber's
i-th sign. Testing on those rays forces f to be the i-th sign or its
negative on *every* chamber. Therefore z is vᵢ or −vᵢ. See
`Chambers.lean` and `Generators.lean`.

## 3. Obtain the path

For 0 ≤ t < 1, include x in the body at t exactly when (1−t)x + t z
belongs to the original body for every signed sum z. By `SignSums.lean`
and `Family.lean`, each such body is a positive dilate of a descendant.
The displacements are interior because t < 1. The bodies increase, and
the distance estimate in `Family.lean` proves continuity before t = 1.

At t = 1 use the contact box. The choices z = ±vᵢ keep the whole path
inside this box. On a strictly smaller concentric box, (1−t)x + t z
eventually lies in the unit ball for every z. For interior z this follows
from the triangle inequality. For z = ±vᵢ it follows by expanding the
squared norm and using the strict upper bound on ⟨x,z⟩. There are finitely
many z, so one threshold works for all of them. See `Endpoint.lean`
and `Path.lean` for continuity at t = 1 and membership in the required closure.

## 4. The minimum argument

`Uniform.lean` establishes the support of the midpoint law. `Basis.lean`,
`Compactness.lean`, `Stability.lean` and `Limits.lean` give existence of
a minimizer, boundedness and continuity. Under the weak comparison at
minimizers, the argument in `Minima.lean` gives minimum zero and propagates
minimality to the whole path. `Isolation.lean` shows how local rigidity of
the zero set of G then forces every minimizer to be a parallelepiped.
`LensBox.lean` proves the forward implication directly. The equivalence
leaves the global sign at minimizers open.

`RigidityProof.lean` uses the equality case from the earlier paper
*Symmetric Convex Bodies within a Small Dimension-Free Total Variation
Distance of the Cube Satisfy the Sharp Slicing Conjecture*. Its local
slicing proof is included in `Midpoint/Support/CubeLocal`. Thus the argument
for Theorem 3.1 does not depend on the sharp asymptotics of Theorem 2.1.
At any point of the path which is a parallelepiped, nearby bodies lie
between two close homothetic copies of it. Since G vanishes along the path,
the equality case makes the set of such points open. It is also closed by
continuity of the relative volume loss. The final point belongs to it,
so the initial point does too.

## 5. The face estimate

Let h ≥ 1 and take a nonnegative convex Lipschitz function on the
h-dimensional cube that vanishes at the origin. The proof in
`FaceEstimate.lean` gives Lemma 5.1 with coefficient
3/(10(4h+2)). Write D(t) = t log(e/t) and Q(t) = t D(t), both zero at
zero. Write dᵢ = 1−|xᵢ| and δ = min dᵢ. The negative primitive of W
at b in [0,1] is at least (3/10)b Q(1−b), by `WeightBound.lean`.

For smooth convex functions, `LineGain.lean` pairs two points differing
only in the sign of coordinate i. Convexity orders their derivatives.
In the derivative integral, integration by parts allows a continuous
weight bounded above by Q(dᵢ) on the cube and invariant under
reflection of coordinate i with the other coordinates fixed.
Use this twice.

1. With Q(δ) as common weight, the sum of the derivative terms controls
   Q(δ) times the difference f(x)−f(0), by convexity along rays.
2. With Q(min(2δ,dᵢ)), integrate by parts again. The derivative of this
   weight vanishes on the constant parts of the coordinate line. Where
   the coordinate attains the largest absolute value, the new term
   contributes at least |xᵢ|D(δ) times f(x). See `Boundary.lean`.
   Each remaining cost is bounded by 4Q(δ) times f(x).

`SmoothFace.lean` combines these estimates. The sum of the contributions
in the second step plus Q(δ) is at least D(δ), because some |xᵢ| = 1−δ.
Smooth approximation, a small upward translation to preserve nonnegativity,
and dominated convergence give the result for the original Lipschitz data.

## 6. Scalar interval estimates in Section 7

`Acceptance.lean` computes the length of the interval of admissible
half-differences. `IntervalIntegral.lean` integrates the square of the
deviation, with any centering constant, against the triangular reference
law. `OneEndpoint.lean` gives the first inequality and a reduction to
equal interval lengths for the second. `IntervalBound.lean` combines
three ranges. In the shortest range the logarithm formula gives the
second-moment estimate directly. In the middle range the proof uses
the common bound 19/400. For long intervals, `LogPair.lean` controls
the sum of two logarithmic terms by a quadratic. `SharpScalar.lean`
shows that every smaller coefficient fails for some scalar interval.

## 7. From intervals to bodies

In `Triangle.lean` a midpoint s with density 1−|s| on [−1,1] and
an independent uniform z give the two endpoints x and y. The substitutions
x = s+(1−|s|)z and y = 2s−x show that the pair has uniform product law.
`ProductLaw.lean` takes the product over the coordinates and proves that
refreshing a coordinate preserves the law. `PairLaw.lean` identifies the
scalar variance from Section 6 of this guide with the actual variance.

By `Sections.lean`, every coordinate section is empty or a centered
interval. Integrating its cost 3U(b) over the base and summing gives M.
`PairSections.lean` expresses the conditional probability along one
coordinate as an average of the scalar tests. Empty sections contribute
zero, as do sections of length zero.

`VarianceMix.lean` and `TensorVariance.lean` use Jensen's inequality and
the Efron–Stein inequality to sum the scalar bounds. The second endpoint
can range over the whole cube for the first test. Finally
Theorem 7.1 in `SharpVariances.lean` gives a counterexample to each
smaller coefficient in every positive dimension. The auxiliary theorem
`simultaneous_sharp` takes both proposed coefficients at once, and its
proof uses a single slab chosen using `sharp_scalar`. The comparison
file states sharpness separately for the two coefficients.

## 8. Conditioning on membership in K

In `ConditionalLaw.lean`, restrict the pair of endpoints to K × K before
taking the midpoint. The resulting measure is d² times the midpoint law
of K. Equivalently it is the midpoint law of the cube multiplied by the
probability that both endpoints are accepted. `Fibers.lean` gives the
product density, the volume ratio for each interior midpoint of the cube,
and invariance of G under the coordinate rescaling on full-dimensional
intersections.

## 9. The variance bound of Theorem 11.1

For an unconditional convex body in the cube in dimension n ≥ 2
with axis contacts and loss 0 < p ≤ 1/100, `SliceBound.lean` proves

    V ≥ min(p²/n, p/n²) / 2000000.

Write tᵢ for a lower quartile of Bᵢ under uniform measure on the cube,
R for the box given by |xᵢ| ≤ tᵢ, and D(x) for the sum of |Bᵢ(x)−tᵢ|.
The integral of D² under the uniform law on K is at most 9nV.
See `QuartileCost.lean` and `Deviation.lean`.

If R has less than nine tenths of the cube's volume, `mass_box_lower`
already implies the result. Otherwise the sum of the widths 1−tᵢ is
at most 1/9. Consider the strip extending a distance (1−tᵢ)/(8n) above
tᵢ on the positive side, with every other coordinate in its own interval.
`TruncatedSlice.lean` interpolates toward the axis contact to prove that
the accepted part of each such slice occupies between 1/2 and 3/4
of the full base cube.

`SliceCharge.lean` resamples on the full cube. The indicator variance is
at least 1/8. The extra rejection caused by truncating the other
coordinates costs at most the sum of their missing widths, hence at most
1/9. This leaves an integral of D on the accepted slice of at least 1/72.
Squaring and integrating in the strip coordinate gives a lower bound on
the integral of D². The strips are disjoint, so `StripCells.lean` can sum
the bounds. The final dichotomy uses `loss_le_widthLoss` and
`quartile_dichotomy`.

Sections 20–25 below supply the exceptional set and gain estimates.
The proof of the second assertion ends in `quartiles`.

## 10. The fixed-dimensional expansion

`Linearization.lean` bounds the loss in each scaled covariance eigenvalue
by the lost trace. The trace is an integral over the entire missing set.
The logarithm then has a quadratic remainder. Boundedness of G in fixed
dimension covers the range of larger losses.

`WeightRatio.lean` evaluates the one-coordinate integral defining W.
`PairScore.lean` and `FailedScore.lean` account for the two endpoints.
Pairs counted twice have probability p². `Weighted.lean` includes the
change in midpoint law and treats empty fibers. `LocalExpansion.lean`
reduces the remaining error to the second moment of the rejected fraction.

For the product q of the midpoint half-widths, the rejected fraction ρ
satisfies qρ ≤ 2p and ρ ≤ 1. Thus qρ² ≤ (2p)^(7/4) q^(−3/4).
The latter power of q is integrable by the product formula. See
`LensLoss.lean` and `EdgeWeight.lean`. In particular `fixed_expansion`
bounds the difference between (1−p)² times the deficit and 2M by
a constant depending on n times p^(7/4).

## 11. The lower bound in Theorem 2.1

Normalize the body using `polar_normalization` and `deficit_linear`.
The face profile f is the gauge minus one. The volume estimate for the
intersection also proves uniform smallness of f, since excluding the
midpoint forces the corresponding intersection to be empty.
`RayProfile.lean` and `RayWeights.lean` use the primitive bound for the
normal coordinate. An upper bound on the derivative of W controls the
other coordinates. The logarithmic factor in the normal term absorbs
the errors. `FaceAverage.lean` gives the polar integration formulas.

Apply Lemma 5.1 on each face of dimension m = n−1. In the notation
D(u) = u log(e/u), a point with either f ≥ t or face distance δ ≥ t
contributes at least f D(t) to f D(f) + f D(δ). The remaining points
have f < t and occupy at most mt of the face. Taking t = √p/(2n)
keeps their total cost small. See `BoundaryMass.lean`, `FaceLocal.lean`
and the final comparison in `LocalComparison.lean`.

## 12. Sharpness in Theorem 2.1

In fixed dimension n ≥ 2, take the cube with |x₁+x₂| ≤ 2−a.
Here the depth parameter a is the decrement in this right side.
For 0 < a ≤ 1/2, the Euclidean unit ball still fits. The theorem
`cut_box` in `CornerBox.lean` proves the enclosing cube is optimal
by bounding the
determinant of each competing system of rows. `CornerLaw.lean` uses
the triangular law of the mean of the cut coordinates to integrate the
removed fraction a²/4 and the depth integral a³/6.
The estimate `M_cut` in `CornerWeights.lean` bounds the error in
approximating M by a³ log(1/a) by 9a³. The estimate `firstOrder_cut`
in `CornerScore.lean` bounds the error in approximating the first-order
term of G by a²/2 by 3a³. The other coordinates have zero contribution
by resampling. In `CornerAsymptotic.lean`, `G_cut_limit` gives G/a² → 1/2
as a decreases to zero. In particular G is positive for all sufficiently
small positive a. For the missing proportion r = a²/4, the deficit divided by
r^(3/2) log(1/r) tends to 8. The expected G divided by G of the
cut tends to 2. Both limits are from positive a.

## 13. The variational equality in Theorem 4.1

In `ColumnPositive.lean` a centered coordinate times a smooth cutoff
tests the divergence identity. Its pairing is the integral of a diagonal
entry, which is positive. The column cost controls this pairing, proving
strict positivity.

For both directions use a strictly positive smooth majorant q of p
with total mass w on the rectangle as close to one as desired.
`Rectangle.lean` and `Marginals.lean` use normalized rectangle measure.
Write Mⱼq for the average over coordinates j through n−1, starting the
indices at zero. Then Mₙq = q and M₀q is w divided by the box volume.
Write lᵢ for the side length in coordinate i. The conditional density is

    dᵢ = Mᵢ₊₁q / (lᵢ Mᵢq).

Its product over i is q/w. `Conditionals.lean` integrates dᵢ along its
coordinate and rescales the result to [−1,1]. `CdfTransport.lean` proves
uniformity by the scalar change of variables, including both strict
and weak inequalities. The average sign of the difference between this
coordinate and an independent one gives back the coordinate itself.

For the upper bound, `Envelope.lean` estimates the error in the sign
pairing when using p in place of q. `ColumnBound.lean` tests the full
divergence against a compactly supported extension of each coordinate.
Only its diagonal derivative contributes. The bound on the singular part
uses the entire variation measure. In `EntropyUpper.lean` the inequality
log x ≤ x−1, summed over the columns, gives the upper bound after the
approximation error tends to zero.

For the lower bound, the columns are explicit in `AuxiliaryField.lean`.
In column i set the diagonal to h = q/dᵢ on the rectangle. The average
Mᵢ₊₁h is independent of coordinate i. For j > i integrate Mⱼh−Mⱼ₊₁h
in coordinate j from its lower endpoint. This primitive vanishes at
both endpoints. The entry in row j is its derivative in coordinate i.
By symmetry of the second derivative, the sum of the divergences of
these entries telescopes to the negative of the diagonal derivative.

Extend by zero outside the rectangle. By `Flux.lean` and
`FieldPairing.lean` the two opposing faces carry mutually singular
measures of mass w, both away from the support of p. The column
cost is √3 times the sum of half the mean absolute difference of
two independent density-part values and the total variation of
the singular part. Here the density part is zero and each column
cost equals √12 w. The product of the diagonal entries is w qⁿ⁻¹.
Using q ≥ p and letting w tend to one gives the reverse bound in
`EntropyDual.lean` and proves the least-upper-bound statement.

## 14. The scalar comparison in Section 12

`Twentieth.lean` proves the scalar twentieth-power comparison in
Section 12 by subtracting nine squares and checking the coefficients
of the remaining polynomial.

## 15. The weighted lower bound in Section 9

`SectionContraction.lean` interpolates each positive section toward its
axis contact. Write fᵢ = 1−Bᵢ. For λ = 1−1/(2n) the contraction gives
fᵢ(λx) ≤ λfᵢ(x) on the projection.

To integrate the difference of the two section lengths, shrink all
coordinates except i, one at a time. A point that enters K does so at
one of these steps. The preceding contractions have Jacobian at least
λⁿ ≥ 1/2. If coordinate j has section radius b and starts with absolute
value at most r, the probability of entry at this step, measured on the
original cube, is at most twice

    min(r,b/λ) − min(r,b).

This expression vanishes for b ≥ r. Otherwise it is bounded by both
2(1−λ)b and 2b(1−b). The primitive estimate now bounds the entry
probabilities by the contributions to M. See `SingleEntrance.lean` and
`PartialScale.lean`.

`BaseLoss.lean` applies the first bound at r = λ and the second at
r = 1−t. The point λx already lies within the inner box, so the estimate
on the inner box controls the term fᵢ(λx). Finally `PolyWeight.lean`
uses a quadratic inequality on the boundary layer and sums the resampling
bounds. For unconditional bodies in the cube in dimension n ≥ 2
with axis contacts, 0 < p ≤ 1/2 and D(√(p/n)) ≤ 1/n²,
`poly_M` gives the coefficient 1/1040 in the lower bound on M.
Section 19 below supplies the improved error estimate needed for Theorem 9.1.

## 16. Centering the pair of failures

For the missing set A of mass p > 0, let bᵢ be the conditional probability
of A given coordinate i, minus p. Let aᵢ be its mean absolute value.
Center the sign of bᵢ by subtracting its mean, then multiply by aᵢ/(8p)
to obtain uᵢ. Since aᵢ ≤ 2p we have |uᵢ| ≤ 1/2. The product of 1+uᵢ
over the coordinates integrates to one. Its log integrates over A to
at most p log(1/p). Each factor contributes at least aᵢ²/(16p) by
log(1+u) ≥ u−u² in this range. Thus the sum of the squares of the aᵢ
is at most 16 p² log(1/p). See `CoordinateBias.lean`, `BiasTilt.lean`
and `EntropyTest.lean`.

`CenteredPair.lean` applies the one-coordinate estimate to both points,
giving the bound 32 p² log(1/p) for the absolute centered product error.
`CenteredIdentity.lean` supplies the exact identity for two failures.
`ExpansionBounds.lean` and `MidpointAverage.lean` complete the deduction
of Theorem 8.1 from `midpointNorm` and `WeightedRemainder`.
Sections 17 and 18 below prove the latter.

## 17. The determinant bound for an event of positive mass

For an event of cube probability δ, let S be three times its conditional
second-moment matrix. It is positive definite since a proper hyperplane
has measure zero. The theorem `event_delta` gives

    tr S − n − log det S ≤ 10000 log(1/δ).

The proof uses a unit lower triangular matrix B for which B S Bᵀ is
diagonal with positive entries vᵢ. The determinant of S is their product.
Take the exponential of the sum of the following expressions over i.

    (3 xᵢ² − 3 (B x)ᵢ²/vᵢ − log vᵢ) / 10000

Its integral over the cube is at most one by integrating the coordinates
in reverse order. Each factor has conditional integral at most one.
`ScalarTilt.lean`, `DriftLog.lean` and `GaussianTail.lean` prove the
scalar inequality. `TriangularTest.lean` proves the product bound.
The logarithm has the required expectation on the event by
`EventMatrix.lean`. Applying the log-density test then proves the claim.

## 18. The determinant remainder

Let Δ(S) be the left side of the bound in Section 17. It is the sum of
r(x) = x − 1 − log x over eigenvalues x of S. Each term is nonnegative.
Applying the logarithmic tangent inequality at √x shows that
(√x − 1)² ≤ r(x). This gives (x − 1)² ≤ 8(r(x) + r(x)²).
So the sum of squared deviations from 1 is at most 8(Δ(S) + Δ(S)²).

Write d for the probability of the body, p = 1−d for the missing
probability, S for the body's matrix and T for the matrix of the
missing set. When p > 0, the identity dS + pT = I gives

    d² tr((S − I)²) = p² tr((T − I)²) ≤ 10⁹ D(p)².

Here D(p) = p(1−log p). When D(p) ≤ 10⁻⁷ we have d ≥ 1/2, and the
trace bound puts all eigenvalues of S above 1/2. Now r(x) ≤ 2(x−1)²
by the tangent inequality at 1/x. For larger D(p), Section 17 gives
d Δ(S) ≤ 10000 directly. See `SpectralDelta.lean`.

Finally `weighted_identity` expresses the difference between d G and
the first-order term as d Δ(S) + 2(d log d + p). The last summand
lies between 0 and 2p². `weighted_remainder` also treats p = 0 and
finishes the estimate with an absolute constant. The next step supplies the
midpoint norm estimate.

## 19. The two midpoint bounds and the polynomial range

The proofs of Theorems 8.1 and 9.1 end in `DualMoments.lean`. Here
is an elementary proof of the needed midpoint estimate that uses
neither polynomial approximation nor a heat equation.

For a measurable test g between zero and one, write h(x) for the
average of g((x+y)/2) over y uniform on [−1,1]. Let m be the mean
of h. On [0,1] write h(x) = m + f(x) + u(x) and
h(−x) = m + f(x) − u(x). Thus f has mean zero and u(0) = 0.
Moving the interval of integration gives explicit primitive formulas
for f and u in `MovingMean.lean` and `Branches.lean`. Let b² and c²
be the integrals of (1−t²) times the squared slopes of f and u.
The identity behind `local_energy` is a sum of two squares. It gives

    m² + b² + c² ≤ E[g((X+Y)/2)²]

for independent uniform X,Y. The variance of the centered primitive
is a double integral against the nonnegative kernel
K(s,t) = min(s,t) − st. Integrating K(s,t)t in t gives s(1−s²)/6.
The weighted inequality 2ab ≤ (t/s)a² + (s/t)b² then bounds the
integral of f² by b²/6. The endpoints have measure zero.
`PrimitiveGap.lean` implements this argument. Cauchy–Schwarz on
[0,x] gives the corresponding bound c²/2 for u.

Weighted Cauchy–Schwarz also gives pointwise bounds on both squares.
`LogEnvelope.lean` integrates polynomial majorants in x and log(1−x)
using the exact moments in `LogPower.lean`. For the fourth moment,
write H for the upper bound on f²/b² when b > 0. Since H ≥ 3/20,
one can bound f⁴ − (3/20)b²f² by b⁴(H² − (3/20)H). This uses
the variance bound a second time. The proofs in `PartMoments.lean`
also handle zero energies. They give

    ∫ f³ ≤ (7/40)b³,   ∫ f⁴ ≤ (183/1000)b⁴,   ∫ f⁵ ≤ (22/100)b⁵,
    3∫ f u² ≤ (121/100)bc².

Expand the third power and average over the two signs. For even g
the odd part vanishes and one can expand the fifth power instead.
`MixedThree.lean` and `EvenFive.lean` prove the scalar inequalities
that finish these bounds. Hölder gives the corresponding bilinear
estimate for a test at the first endpoint and a test at the midpoint.
`PairTensor.lean` applies the scalar bound to one pair of coordinates
and uses induction on the remaining pairs. `PairAverage.lean`
checks that midpoint averages of coordinatewise even indicators
have the required symmetry.

Finally `midpoint_norm` gives the two estimates of Section 8 on
indicators. The conditional rejection probability is at most twice
the midpoint average of the missing-set indicator. Applying the
weighted remainder and the pair identity gives `expansion`. The
lower bound in Section 15 then gives `polynomial_range`. For the
constant C in `small_loss_power`, the proof takes the fortieth
power of the smaller of 1/2 and 1/(40C).

## 20. Exceptional midpoints

`Exceptional.lean` and `TenthCost.lean` prove the probability estimate
for the exceptional midpoint set with errors of orders four and ten.
Both use an arbitrary measurable test A between zero and one.
Multiplying A by the section length B gives the density factor in
the first base. The other base contributes at most one before
normalization. The coordinate removed from the base can be left
as an independent variable, since B does not depend on it.

Let T denote averaging the first endpoint given the midpoint. The
exceptional condition is T(1−B) > κ. The preceding bilinear estimate
applies to B A and T(1−B), the latter being even in every coordinate.
This gives the product of the two means of B A and 1−B raised to 4/5.
Young's inequality gives a small multiple of the first mean plus a
constant times the fourth power of the loss.

For the tenth power, use two successive averages S = T* T. The new
bilinear estimate raises the first mean to 19/20 and the loss to 1/2.
Here is the scalar argument for that change. For even functions the
kernel on [0,1] is

    K(x,t) = log 4 − log(1 + max(x,t)) − log(1 − min(x,t)²)/2.

`KernelAverage.lean` and `TwoStep.lean` derive this formula. For
x ≤ 1/2, |K(x,t)−1| ≤ 2/5. For x ≥ 1/2, the absolute differences
between two values in a row are dominated by the absolute differences
of the following elementary function, with y = 1−t.

    −(log y)/2 + y/4 + y²/16 + y³/48

Its squared distance in L² from 125/192 is at most (17/40)² by
explicit integration. Choose a point where the function equals this
constant. Subtracting the corresponding kernel value from the entire
row leaves the action on centered functions unchanged. This proves
the supremum estimate in `RowNorm.lean`. The same file derives the
factor 1/6 in L² from the centered primitive inequality.

`TwentiethMean.lean` combines the two bounds using a polynomial
inequality. `HigherPair.lean` gives the product estimate by induction
on the coordinate pairs. The resulting `bad_ten` bounds the contribution
of the exceptional set under the sampled base law. Sections 21–25 combine these
estimates with the conditional Jensen gains to prove
the lower bounds for the deficit in Theorems 10.1 through 12.1.

## 21. The inner box and the section comparison

When K contains the inner box with thicknesses τ, each missing
section length is bounded by τᵢ plus the sum of indicators of the
coordinate tails. The kernel in Section 20 is bounded above by
2 − log(1−t). Integrating over a tail of width a costs at most
3D(a). Thus the conditional probability of a bad midpoint given
the first endpoint is bounded by 4 times the sum of D(τᵢ) divided
by κ under the reference law. `BoxTail.lean` carries the bound
over to the sampled base law, without an additive error.

`SectionCharge.lean` defines `badVariance` by taking A to be the
squared deviation of the section length from its sampled mean.
`SectionComparison` bounds the deficit from below
by a positive constant times V minus a constant times the sum of
these exceptional contributions. `bound_from_section` and
`box_from_section` combine the probability estimates with this bound.
The proof of the bound itself ends in `section_comparison`.

## 22. The two Jensen gains

`CoordinateEntropy.lean` extends the product entropy inequality to
densities between zero and one. Add a positive constant, use the
finite-product theorem from Tetsuya Kaji's library and pass to the
limit by continuity of x log x at zero and dominated convergence.
The same argument for two arbitrary factors is in `EntropyGain.lean`.

For a fixed midpoint, normalize the reference lens to the cube. Write
R for the fraction of accepted points in that cube. Given the other
coordinates, write q for the fraction of a coordinate line that is
accepted. Let U be the average of q³ over the other coordinates.
Thus R is the average of q. For every linear predictor from the
other coordinates, the integral of the squared residual on a
line is at least q³/3. For the residual t+b, `line_lower` compares
the accepted set with the interval of length 2q centered at −b on
the real line. `LineMoment.lean` and
`Pivot.lean` combine this with a triangular factorization. Each
normalized diagonal entry after elimination is at least U/R.
The original body's covariance is diagonal by sign symmetry.

`FiberPivots.lean` bounds the deficit below by a sum of coordinate
contributions, using the entropy and determinant inequalities above.
`JensenPivot.lean` identifies two gains in each contribution.
The first compares R log(U/R) with twice the average of q log q.
The second is the product entropy inequality in the coordinate of
the midpoint and the remaining fiber variables. The file proves
that both gains are nonnegative. `LengthPenalty.lean` subtracts the
cost of the normalized section lengths.

`QuantitativeGain` states how much the gains exceed twice that cost,
allowing the exceptional charge of Section 21. The next sections give
the quantitative argument.

## 23. Long sections

`StrongPivot.lean` bounds the first Jensen gain pointwise by the
average of q(q−a)² from below, with a = √(U/R) when R > 0.
If the two section lengths b and c are at least 1−δ, then on the
band 1/2 ≤ t ≤ 1−2δ the line acceptance is

    q = (b+c−2t)/(2(1−t)) ≥ 1/2.

Integrating over the band gives a factor log(1/(4δ))/8 times any
integrable nonnegative lower bound for the conditional squared
deviation of b+c from an arbitrary center on these pairs.
This is `near_gain` in `NearScatter.lean`.

`EvenContraction.lean` gives a related bound on the variance
of a midpoint average of a coordinatewise even test between zero
and one. Interpolating the 5/4 norm between the mean and the second
moment gives a factor 2/5. Translation and rescaling extend this bound
to signed tests with absolute value at most one.

## 24. Section lengths away from one

The proof works with the original half-lengths b and c, both between
zero and one. A length is long if it is at least 1−δ. Let m be the
sampled mean and Z = (b−m) on the long sections, zero elsewhere.
All averages in this paragraph use the uniform reference cube. The two
quantities used to pay the costs are the mean N of Z² and the integral
F of b³ over a ≤ b < 1−δ, where a is a small positive cutoff.

`ProjectedLength.lean` applies the multiplicative Brunn–Minkowski
inequality to the sets where the length is positive and where it is
at least 1/2. Their midpoints have length at least 1/4 by convexity.
When p ≤ 1/4 this bounds the probability of 0 < b < 1/2 by four times
that of 1/4 ≤ b < 1/2. Consequently the probability of 0 < b < 1−δ
is at most 264 F for a,δ ≤ 1/4. The cost from b < a is at most
512 D(a) F before normalization. See `FarMass.lean` and
`LengthBudget.lean`.

Fix the other midpoint coordinates. Let q be the line acceptance
as in Section 22, averaged in the coordinate t against the triangular
law and in the remaining offset z against the uniform cube. The
t-average of q is bc. Keep the first Jensen gain on long pairs as
in Section 23. Apply the two-factor entropy inequality again, this
time to q restricted to long pairs. Subtracting bounds the entropy
contribution of all other pairs from below. The only error in that
subtraction is controlled by the logarithm of the retained mass of
long pairs. Away from exceptional midpoints it is uniformly small.
See `MixtureData.lean`, `PivotSplit.lean` and `MixtureLaw.lean`.

If at least one length is short, q vanishes outside |t| ≤ 1−δ/2.
The triangular probability of this interval is 1−δ²/4. Applying the
tangent inequality for the cube function at bc inside this interval
gives a lower bound (1+δ²/2)(bc)³ on the t-average of q³. The two
Jensen gains together therefore cover the cost on a ≤ b < 1−δ
with a surplus proportional to δ² F. The same calculation treats c.
`FarYield.lean` includes the case where both lengths are short.

## 25. Combining the estimates

For long pairs, `NearTerms.lean` bounds the squared deviation about
any center. Subtracting the conditional mean costs at most 22/5
times the squared midpoint average of Z, plus an error from excluding
short pairs. After averaging, the factor 2/5 of Section 23 leaves
a positive coefficient because 2 − (22/5)(2/5) > 0.
`LongMean.lean` controls the error from the mean of Z using the
identity that the integral of b(b−m) is zero. The independence of
the reference endpoints bounds the remaining cross terms.

`LocalGain.lean` proves the conditional estimate.
`BadPair.lean` and `PairCharges.lean` charge the excluded
midpoints to `badVariance`. `PairAccounting.lean` evaluates the
averages of all other terms. Choose δ first so the factor in Section
23 is at least 1000. Choose a next to make D(a) small compared with
δ². Finally choose the exceptional threshold and the allowed loss.
All these choices are independent of the dimension.

The theorem `quantitative_gain` in `MixtureComparison.lean` proves
the required estimate in each coordinate. Summation gives
`section_comparison`. The final statements are `mixtures`,
`quartiles` and `higher_moment_range`.

## 26. Conditioning on local events

The proof of Theorem 6.1 begins in `LocalEvents.lean`. It uses
a finite list of measurable events, each depending on a set of
coordinates called its site. Two functions on disjoint sites
integrate independently. This follows by taking those coordinates
from two independent copies of the product space.

Assume `E.small J`. For every event, the sum of the probabilities
of events in J meeting its site is at most 1/4. When passing J has positive
probability, `SparseDeletion.lean` bounds each
failure probability conditional on passing J by twice its unconditional
probability.
The proof removes all neighbors,
then restores them with a union bound and induction. `SparseDegree.lean`
sums the local errors, and `SparseVolume.lean` bounds the logarithmic
volume loss. `FirstFailure.lean` partitions the lost set in each
coordinate by the first active constraint through it. `CenteredLocal.lean`
estimates the resulting integrals of centered functions. The errors
are controlled by sums of squared probabilities and by intersections
of failures at neighboring sites.

## 27. Conditional losses at midpoints

The proof uses power 3/2 for the error. The desired lower bound has
the same power multiplied by a logarithm that grows as the excluded
probability tends to zero. `MidpointEvents.lean` defines the accepted
fraction and the loss relative to a larger accepted set.
`DropEstimate.lean` bounds the cost of adding a group of constraints
by the sum of their individual costs times a constant depending on
the number added. The same file proves the one-step recursion by
removing the neighbors and using independence on the remaining
coordinates, first for the offsets and then for the midpoints.

`DropSum.lean` maximizes each cost over the finite collection of
subsets of constraints imposed earlier, including the empty subset,
and sums the recursion. `MissDensity.lean` changes variables
on the site of a single event. The product density gives a finite
integral because each radius contributes a power −1/2 against
Lebesgue measure. This bounds the total cost of releasing the
constraints through each coordinate by a constant times the sum
of the excluded probabilities raised to 3/2.

## 28. The sparse determinant and trace errors

`SparseEntropy.lean` compares the one-coordinate entropy to the
acceptance probability after removing every constraint on that
coordinate. The entropy bound uses the same cost as in Section 27.

For the determinant, `CapTail.lean` and `LinearFourth.lean` bound
the fourth moment of every linear form of variance one on the
symmetric convex body. The midpoint inequality for caps and
Chebyshev's inequality imply that for t ≥ 32, the probability of
exceeding 3t in absolute value is at most 1/512 of that of
exceeding t. Integrating this tail inequality gives a uniform
fourth moment.

Suppose a coordinate is free on an enlargement of the body and
write β for the relative mass of the body in the enlargement.
If h is the fraction of a line accepted, integration of the
quadratic and cubic tangents at β gives the bounds on h needed
in `FreeExtension.lean`. The integral of the coordinate over the
accepted part of a line, with uniform probability on the whole
line, has absolute value at most the lesser of h and 1−h, hence
at most 2h(1−h).
Hölder's inequality with the fourth moment bounds the correlation
between that coordinate and a linear predictor formed only from
the other coordinates, with second moment one under the uniform
law on the body, by 2000(1−β)^(3/4). Completing the square gives a bound proportional to
(1−β) to power 3/2 on the reduction in variance. The argument
ends in `delta_free` in `PivotDiagonal.lean`.

`SparseFiber.lean` applies this estimate after rescaling the lens.
`SparseBias.lean` controls the quadratic terms in the marginal
changes, and `SparseExpansion.lean` combines the three errors.
The statements `direct_event_bound` and `deficit_event_bound` in
`SparseLeading.lean` reduce the remaining problem to local integrals
and intersections of neighboring events.

## 29. Assigning failures to faces

Join two coordinates when they belong to a common constraint.
`CutSites.lean` uses the coordinates at distance at most two from
each i. The event at i requires a failed constraint through i and
a maximum of |x| at i among those coordinates. Each constraint also
gets a residual event where it fails and none of its coordinates
receives a face event. Together these events exclude exactly the
original points, including ties.

In `CutPairs.lean`, two distinct face events at distance at most
two can meet only at a tie, which has probability zero. Farther
apart, the tests for incident failures use disjoint coordinates.
This bounds their joint probability by a product. A pair involving
a residual event costs at most the entire probability of that event.

`CutLaws.lean` proves the uniform projection law. `CutDepth.lean`
then bounds the residual probability by a constant times the integral
over the failure of one minus the largest absolute coordinate on
the constraint. Indeed this difference is precisely the probability
that an independent coordinate is larger. The difference is uniformly
small on a failure, so the residual part of the integral can be moved
to the left. The theorem `Cuts.sparse.charges` gives both resulting
bounds in terms of the face events.

## 30. Integrating one pair of opposite faces

`SectorIntegral.lean` integrates an even continuous function over
the missing part of the two opposite cones at a coordinate i.
Reflection gives twice the integral on the positive cone. The change
of variables uses the radial power in Section 6 of the paper.
For the gauge profile f, the probability of this event is at most
the face average of f. Its integral of 1−|xᵢ| is at most the average
of f².

For the direct estimate, `FaceShrink.lean` uses the affine
approximation estimate `Face.face_estimates`. Write a for the mean
of f and e(x) for the error after subtracting a and the fitted
linear form. Convexity and f(0) = 0 imply

    a ≤ |e(x)| + 2 |e(x/2)|.

A change of variables costs at most 2ᵐ on a face of dimension m.
The affine approximation estimate bounds the average of |e| by
12375000 times the integral of f against the sum of 3xᵢ²−1.
Thus the last integral controls a by a positive dimension-dependent
factor. `SectorScore.lean` bounds the error from integrating radially
by a constant times the average of f². The uniform smallness of f
allows this error and any fixed multiple of the depth integral.

For the logarithmic estimate, `SectorWeight.lean` keeps half of
the positive normal contribution to cover any fixed multiple of
the depth integral. The other half and the tangential estimate
give the bound with p raised to 3/2 times log(e/p) for the
probability p of the face event. The face of dimension zero has
profile zero.

## 31. Summing the sparse bounds

`SectorModel.lean` lists the coordinates of each neighborhood and
forms the body cut out by the constraints through its center. It
retains all axis contacts. Its missing mass is at most the sum of
the incident excluded fractions. `SectorUniform.lean` takes minima
over the finitely many possible dimensions of these bodies.

`CutCharges.lean` transfers both sums in Theorem 6.1 from constraints
to coordinates. For the logarithmic sum, select the largest face
probability on each constraint and use the incidence bound. In
`CutBounds.lean` the chosen depth coefficient covers both residual
events and neighboring pairs. The remaining error is at most a
constant times the sum of the excluded fractions raised to 3/2.
In `SparseBounds.lean`, `rate_absorb` covers this by part of either
leading sum as soon as each fraction is sufficiently small. The
constants are independent of the ambient dimension and of the
retained mass. The theorem is `Midpoint.sparse_bounds`.
For a proper cut at least one constraint has positive loss by
`Cuts.sparse.some_positive`. Thus `sparse_strict` gives both strict
signs for the same range of cuts.

## 32. How to check the proof

The verification script builds `RegistrySolution` with Lean 4.37.1.
It checks that the axiom list for every theorem in `comparator.json`
uses only the three standard axioms. Lake Comparator compares those
proofs with the separately elaborated types in `RegistryChallenge`.
It also checks the definitions used by the types. Comparing these
statements with the paper requires reading the definitions as well
as the theorem names. The [claim map](CLAIM_MAP.tsv) identifies the
printed results. The comments above the compared theorems name their
hypotheses. Shorter comments in the library describe a step in the
argument. What is proved is the Lean statement below the comment.

The independent checker nanoda also accepted the exported proofs.
Both the bundled version 0.4.31 and the standalone version 0.4.32
checked the same solution export. The ordinary verification script
uses the Lean kernel and Lake Comparator.

The proof uses Mathlib for product measures, Bochner integration,
convexity, differentiation, finite-dimensional linear algebra and
the LDL decomposition. [Third-party sources](THIRD_PARTY.md) lists
the other adapted Lean results and their licenses. The proof of
the local equality case used for Theorem 3.1 is included.
