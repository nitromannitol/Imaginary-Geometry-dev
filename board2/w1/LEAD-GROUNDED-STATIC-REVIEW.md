07:49Z — Read-only source review of lead N27_5GroundedPotential and
N27_5GroundedBank against actual strict interfaces. The mathematical chain
is correct: bankPush_cov_le(B:=A) applied to the actual confPushTest gives
the exact squared norm of ambientRiesz A χ by ambient_cov_eq_inner; the
square of the complementary covariance inner product follows from
abs_real_inner_le_norm, mul_pow and nonnegative multiplication. No extra
hypothesis is needed. Dirac probability, constant D and g correctly turn
the deterministic bound into CollarMoment (hψ.trans hOR) and extract an
actual witness via ae.exists. The grounded_bank_oddAcross proof uses the
exact frozen e.grounded pairing, actual sourceTerm_test, χ compact support
in A and hOne on its support. The subtraction represents the same
ambientCovDist with the correct positive sign. hEq in OddAcrossHyp is
EqOn u g, hence the direction in the final Tendsto.congr' is right.
The zero limit uses the actual reflection, no choice of value on the base.
All referenced signatures match by static review, modulo routine
elaboration/namespace inference. No concrete mathematical gap found.
This review is not actual Lean verification. N25_6ReceivingGrounded uses
the identical argument with plateau zero and g-m.
