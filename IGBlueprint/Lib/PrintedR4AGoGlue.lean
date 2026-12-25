import IGBlueprint.Lib.PrintedR4AGoLaw
import IGBlueprint.Lib.PrintedR4AGoCover
import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N17_2Chart

/-!
# Identifications for the covering of the singular line

The field of the drive has the law of the field with the mirror data, and moved to the cone point
and read on a travel disc it depends only on the field near the disc.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric Complex
open scoped NNReal ENNReal Real ComplexConjugate
open QuantumZipper (H)
open InteractingSLE LQGMetric InteractingSLE.Dimension

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin

theorem qU₀_cast {k α β : ℝ} {z : ℂ} {n n' m m' : ℕ} (e : n' = n) (f : m' = m)
    (ρL : Fin n → ℝ) (ρR : Fin m → ℝ) (xL : Fin n → ℝ) (xR : Fin m → ℝ) :
    qU₀ k α β (fun i => ρL (Fin.cast e i)) (fun i => ρR (Fin.cast f i)) z
      (fun i => xL (Fin.cast e i)) (fun i => xR (Fin.cast f i)) = qU₀ k α β ρL ρR z xL xR := by
  subst e f
  rfl

/-- The law of the field of the line, from the coupling stated with the data of the word. -/
theorem law_of_word {k α β x θ : ℝ} {z : ℂ} (hk : 0 < k) (hz : 0 < z.im) {b : Steps}
    (hb : b.valid) {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h' : Ω → DistOn upperHalfPlaneOpens} (hm : Measurable h')
    (hgff : IsZeroBoundaryGFF upperHalfPlaneOpens (fun ω => h' ω -
      SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens
        (qU₀ k α β (b.word k x θ).ρL (b.word k x θ).ρR (z - x) (b.word k x θ).xL
          (b.word k x θ).xR)) μ) :
    HasLawOn μ (fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω))
      (gffLaw hWin (mirrorMean b α β z)) := by
  have eL : (b.word k x θ).left.length = InteractingSLE.flowLineNL b.value b.changes x := by
    simp [Steps.word]
  have eR : (b.word k x θ).right.length = InteractingSLE.flowLineNR b.value b.changes x := by
    simp [Steps.word]
  have h1 : (b.word k x θ).ρL =
      fun i => InteractingSLE.flowLineRhoL k b.value b.changes x θ (Fin.cast eL i) :=
    funext fun i => congrArg Prod.snd (List.get_ofFn _ i)
  have h2 : (b.word k x θ).ρR =
      fun i => InteractingSLE.flowLineRhoR k b.value b.changes x θ (Fin.cast eR i) :=
    funext fun i => congrArg Prod.snd (List.get_ofFn _ i)
  have h3 : (b.word k x θ).xL =
      fun i => InteractingSLE.flowLineXL b.value b.changes x (Fin.cast eL i) :=
    funext fun i => congrArg Prod.fst (List.get_ofFn _ i)
  have h4 : (b.word k x θ).xR =
      fun i => InteractingSLE.flowLineXR b.value b.changes x (Fin.cast eR i) :=
    funext fun i => congrArg Prod.fst (List.get_ofFn _ i)
  rw [h1, h2, h3, h4, qU₀_cast eL eR] at hgff
  exact law_of_qzero k α β x θ z hk hz b hb hm hgff

theorem read_moveField_window {V V' : Window} (e : V = V') (d : TravelDisk) (p : Seed) (w : ℂ)
    (v : ℝ) (l : Sheet) (a : ℂ) (f : HField) :
    d.read p w v l (moveField V a 0 f) = d.read p w v l (moveField V' a 0 f) := by
  subst e
  rfl

/-- Moving the field of the line to the cone point is moving the field built from the drive to the
cone point seen from the start. -/
theorem moveField_flowField {V : Window} {z p0 : ℂ} {x c : ℝ} (hp0 : p0 = z - x)
    (hVz : ∀ w ∈ points V, w + z ∈ points hWin) (h' : HField) :
    moveField V z 0 (Exist.flowField (-x) (-c) h') = moveField V p0 0 (shift h' (-c)) := by
  have hVp : ∀ w ∈ points V, w + p0 ∈ points hWin := fun w hw => by
    have h1 : 0 < (w + z).im := hVz w hw
    show 0 < (w + p0).im
    rw [hp0]
    simpa using h1
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply hVz, moveField_apply hVp, Exist.flowField_apply, N25_2Pin.shift_apply]
  have e : InteractingSLE.Chart.pushTest (Exist.isConformal_shiftChart (-x)) (bk z hVz φ)
      = bk p0 hVp φ := by
    ext w
    rw [Exist.pushTest_shiftChart_apply, bk_apply, bk_apply]
    congr 1
    rw [hp0]
    push_cast
    ring
  have h1 : ∫ w, bk z hVz φ w = mass φ := mass_bk hVz φ
  rw [e, h1, mass_bk]

theorem moveField_congr_restrict {U V D : Window} (hVU : V ≤ U) (z : ℂ) (c : ℝ)
    (hDV : ∀ w ∈ points D, w + z ∈ points V) {f f' : Fld U}
    (h : restrictField V f = restrictField V f') : moveField D z c f = moveField D z c f' := by
  have hDU : ∀ w ∈ points D, w + z ∈ points U := fun w hw => hVU (hDV w hw)
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply hDU, moveField_apply hDU]
  congr 1
  rw [← N27_4.restrictField_apply_of_coe hVU f (bk z hDV φ) (bk z hDU φ) (fun _ => rfl),
    ← N27_4.restrictField_apply_of_coe hVU f' (bk z hDV φ) (bk z hDU φ) (fun _ => rfl), h]

/-- Where the field of the coupling is `g` plus a smooth function, the field of the drive without
that function is `g` without the constant. -/
theorem restrict_unshift {O : Window} (hO : O ≤ hWin) {g h' S : HField} (c : ℝ)
    (h : restrictField O (g + S) = restrictField O h') :
    restrictField O (shift h' c - S) = restrictField O (shift g c) := by
  refine N25_2.fld_ext fun φ => ?_
  have e : (g + S) (asTest hWin φ) = h' (asTest hWin φ) := by
    have := congrArg (fun T : Fld O => T φ) h
    simpa only [N2_3R.restrictField_apply hO] using this
  have e' : g (asTest hWin φ) + S (asTest hWin φ) = h' (asTest hWin φ) := e
  rw [N2_3R.restrictField_apply hO, N2_3R.restrictField_apply hO]
  show shift h' c (asTest hWin φ) - S (asTest hWin φ) = shift g c (asTest hWin φ)
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, ← e']
  ring

theorem shift_neg_shift {V : Window} (g : Fld V) (c : ℝ) : shift (shift g (-c)) c = g := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  ring

theorem map_translate_translate (γ : Curve) (a b : ℂ) :
    (γ.map (translate b)).map (translate a) = γ.map (translate (a + b)) := by
  rw [N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _)
    (N5_2.continuous_translate b).continuousOn (mapsTo_univ _ _)
    (N5_2.continuous_translate a).continuousOn]
  congr 1
  funext q
  induction q using OnePoint.rec with
  | infty => rfl
  | coe y =>
    show pt (y + b + a) = pt (y + (a + b))
    rw [add_comm a b, add_assoc]

theorem germ_congr {x x' y : ℝ → ℂ} {s t : ℝ} (h : Germ x y s t) (e : ∀ᶠ r in 𝓝 s, x' r = x r) :
    Germ x' y s t := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  obtain ⟨δ, hδ, hδe⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 e
  have hsub : Icc (s - min ε δ) (s + min ε δ) ⊆ Icc (s - ε) (s + ε) :=
    Icc_subset_Icc (by linarith [min_le_left ε δ]) (by linarith [min_le_left ε δ])
  refine ⟨min ε δ, lt_min hε hδ, σ, h0, hσ.cont.mono hsub, hσ.mono.mono hsub,
    fun r hr => (hσ.pos r (hsub hr)).trans (hδe ?_).symm⟩
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith [hr.1, min_le_right ε δ], by linarith [hr.2, min_le_right ε δ]⟩

theorem arc_congr {α β : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t) (h : ∀ m ∈ Icc s t, α m = β m) :
    arc α s t = arc β s t := by
  have h' : ∀ u : unitInterval, pt (α (s + (t - s) * u)) = pt (β (s + (t - s) * u)) := by
    intro u
    have h0 := u.2.1
    have h1 := u.2.2
    rw [h _ ⟨by nlinarith, by nlinarith⟩]
  unfold arc Curve.ofFun
  congr 2
  funext p
  exact propext (forall_congr' fun u => by simp only [h' u])

end IGBlueprint.PrintedIV.R4A
