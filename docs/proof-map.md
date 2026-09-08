# Complete classification proof map

The formal endpoint is `GraphMatrices.Classification.full_dense_sign_classification` in `FullClassification.lean`. It has exactly `FullClassificationStatement`; the endpoint checker confirms that no additional hypotheses occur and that all transitive axioms are among Lean's standard three. The reproducible whole-project result is recorded in `verification/full_classification.json`.

## Mathematical statement

`ClassificationTarget.lean` defines the actual globally injective graph matrix under the constructed independent off-diagonal fair-sign law. Its norm is the Euclidean operator norm. Every finite simple shape H and every real p>0 have positive lower and upper constants at

    n^((h+i0-s)/2) * log(2n)^(b*/2).

The parameters are the actual minimum separator cardinality s, isolated interior count i0, and maximum attached floating-component count b*. Boundary vertices are allowed in separators; common boundary roles give zero-length paths. The result includes all boundary sizes, overlaps, and empty types.

## Unconditional lower bound

`FullExpectedLower.lean` proves `expected_lower_all_shapes`: a positive shape-dependent constant times the stated rate is eventually at most the expected actual graph norm.

The proof uses equal role pools, Fourier projection with boundary-fixing automorphism multiplicities, the exact separator LDR factorization, normalized-column gauges, and a simultaneous product excursion at one packed separator assignment. `GlobalPackedPrimitive`, `GlobalPackedLaw`, and `ConditionalProductMoments` connect the shared internal signs and independently resampled attaching signs to actual independent coordinates. The proof does not multiply separately attained component maxima.

`ConnectedMomentCounting`, `ConnectedScalarMoments`, `ConditionalScalarMoments`, and their analytic wrappers prove the connected scalar moment and sampling estimates. `FloatingProductMaxBounds`, `FloatingLogOrder`, `ActualFloatingExcursions`, and `FloatingMaximumLower` establish the logarithmic lower factor. `ColoredCoreLowerBound` combines this with actual separator side matrices.

`NoIsolateLowerBound` incorporates original boundary-free components using the exact colored scalar factorization and fixed-order scalar moments. `GenericExpectedLower` handles floor-sized pools and the uncolored transfer. `IsolatedInteriorReduction` supplies the exact falling-factorial identity, and `IsolatedFactorRates` its asymptotic rate. Empty shapes are treated directly.

## Unconditional upper bound

`GraphPoolWalshLift` identifies the actual colored Walsh lift with the exact sum over occupied abstract edge patterns. `GraphPatternAssignmentCount` and `GraphOccupationSchur` prove the concrete transition counts and the noncritical Schur estimate, including the saved half-power of n.

For critical patterns, `GraphOccupationFactorization`, `FloatingOccupationFactors`, and `CriticalMiddleFactor` prove the exact side/register/component product. `BoundaryCreationNorm` and `SideCreatorTransport` prove actual side-creator bounds. `OccupationCommutator`, `RootedScalarCreation`, and `FloatingOccupationNorm` prove connected floating creator and annihilator bounds on arbitrary occupied states. The proof uses an actual operator estimate here, not just vacuum moments.

`RegisterProductBounds` supplies the actual Euclidean block-diagonal bound. `GradedProductBounds` proves exact cutoff insertion through finite products. `CriticalPatternUpper.critical_pattern_cutoff_bound_uniform` combines all of these into the actual finite masked-pattern bound, with no remaining norm or counting premises.

`CriticalArithmetic`, `CriticalProductArithmetic`, `CriticalRoleCounts`, and `CoreUpperRates` turn the finite creator budgets into the exact polynomial and logarithmic exponents. `UpperLogOrder` proves all required small-error estimates for a logarithmic moment order. `VacuumMomentExtraction` and `ColoredVacuumUpper` extract the actual positive-p norm bound from the cutoff lift.

`GraphCriticalPatterns.core_colored_moment_upper`, in `CoreColoredUpper.lean`, is the unconditional boundary-core upper estimate for arbitrary role pools. `GlobalUpperAssembly` then handles actual independent rootless factors, uniform color averaging, isolated interiors, and empty shapes. This proves `moment_upper_all_shapes` in the endpoint module.

## Final assembly

`ClassificationAssembly.full_of_expected_lower_and_moment_upper` uses the expected lower bound and the second-moment upper bound to obtain a fixed positive lower probability, and hence lower bounds for every p>0, including p<1. Combining this with the proved upper bounds gives the complete fixed-moment classification. `expected_dense_sign_classification` specializes it to p=1.

## Verification and scope

`GraphMatrices.lean` imports every project source module. `verify.ps1` builds the project, rejects prohibited proof shortcuts, audits exported theorem dependencies, and records source hashes. `FullClassificationAudit.lean` checks the exact endpoint type and transitive axioms; `verify_full.ps1` runs both checks and writes a completion certificate only on success.

The main endpoint certifies report 96 equation (2.1) and its expected-norm specialization. The separate stronger growing-p, tail, almost-sure, and asymptotic limited-independence statements are outside this endpoint. This distinction does not leave any premise of the fixed-moment classification unproved. See `verification/statement_review.md` for the independent statement comparison.
