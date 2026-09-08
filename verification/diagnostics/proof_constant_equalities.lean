import Solution

/-! Local diagnostic only. These equalities explain compiler-generated
numeral-proof differences between the frozen Challenge and Solution.
This file is not a build target or an independent proof checker. -/

#check GraphMatrices.fairBitLaw._proof_1
#check GraphMatrices.polynomialExponent._proof_1
#check GraphMatrices.Classification.Shape.rate._proof_1

example : GraphMatrices.fairBitLaw._proof_1 =
    GraphMatrices.polynomialExponent._proof_1 := rfl
example : GraphMatrices.fairBitLaw._proof_1 =
    GraphMatrices.Classification.Shape.rate._proof_1 := rfl
