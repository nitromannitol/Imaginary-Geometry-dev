import IGBlueprint.Lib.N79_1FofTxt
import IGBlueprint.Lib.N40_2CorGlue
import IGBlueprint.Lib.N46_1LoopCurves

/-!
# Node 79.1, `fore_followed`: the clause up to a time is read from the driver and the field off a closed set
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fof

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N79_1FollowedTransfer
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- The clause at all times before `T`. -/
def ClauseTo (k s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (T : ℝ≥0) (y : DiskPair) : Prop :=
  ∀ t : ℝ≥0, 0 < t → t < T → radialTip y.1.W t ∈ Ω → Clause k s Ω Z y.1.W y.2 t

/-- A change of the field in a disc reads the field in every larger window. -/
theorem pull_restrict {V O : Window} (hV : V ≤ dWin) (hO : O ≤ V) {b : ℂ → ℝ} (hb : ContinuousOn b (points O)) (φ : DiskField) :
    pullAdd O id b (restrictField V φ) = pullAdd O id b φ := by
  rw [← N21_2.pullAdd_id_restrict hV, N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) (fun z hz => hV hz) continuousOn_const
    differentiableOn_id (injOn_id _) (fun z hz => hO hz) hb]
  simp only [Function.id_comp, zero_add]

/-- The ray in a disc reads the field in every larger window. -/
theorem ray_congr {V : Window} (hV : V ≤ dWin) {k s β : ℝ} {c z : ℂ} {δ η ε : ℝ} (hηε : η < ε) (hO : ball c ε ⊆ points V)
    (hβ : ∀ ζ ∈ ball c ε, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re) {φ φ' : DiskField} (h : restrictField V φ = restrictField V φ') :
    ray k s β (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z φ = ray k s β (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z φ' := by
  have hp : points (win (ball c η)) ⊆ ball c ε := interior_subset.trans (ball_subset_ball hηε.le)
  have hle : win (ball c η) ≤ V := fun x hx => hO (hp hx)
  have hb : ContinuousOn (fun ζ => s * argAt β ζ) (points (win (ball c η))) :=
    continuousOn_const.mul (continuousOn_argAt (g := fun ζ => ζ) continuousOn_id fun u hu => hβ u (hp hu))
  unfold ray
  rw [← pull_restrict hV hle hb φ, ← pull_restrict hV hle hb φ', h]

theorem off_le (K : Set ℂ) : win (D \ K) ≤ dWin := interior_mono sdiff_subset

/-- **The clause up to `T` is a function of the driver up to `T` and of the field off `K`**. -/
theorem clauseTo_congr {k s : ℝ} {Ω K : Set ℂ} {Z : ℕ → ℂ} {T : ℝ≥0} (hΩD : Ω ⊆ D) (hΩK : Disjoint Ω K) {y y' : DiskPair}
    (hW : Continuous y.1.W) (hW' : Continuous y'.1.W) (he : cutRead T K y = cutRead T K y') (h : ClauseTo k s Ω Z T y) : ClauseTo k s Ω Z T y' := by
  have h1 : EqOn y.1.W y'.1.W (Iic T) := by
    have h2 : (fun r : ℝ => y.1.W (min r.toNNReal T)) = fun r : ℝ => y'.1.W (min r.toNNReal T) := by
      refine Continuous.ext_on Rat.denseRange_cast (hW.comp (continuous_real_toNNReal.min continuous_const)) (hW'.comp (continuous_real_toNNReal.min continuous_const)) ?_
      rintro _ ⟨r, rfl⟩
      exact congrFun (congrArg Prod.fst he) r
    intro t ht
    have h3 := congrFun h2 (t : ℝ)
    simpa only [Real.toNNReal_coe, min_eq_left (mem_Iic.1 ht)] using h3
  have h2 : restrictField (win (D \ K)) y.2 = restrictField (win (D \ K)) y'.2 := congrArg Prod.snd he
  have htip : ∀ {u : ℝ≥0}, u ≤ T → radialTip y.1.W u = radialTip y'.1.W u := fun hu => N27_1.DiskCongr.radialTip_congr h1 hu
  have hcov : ∀ {u : ℝ≥0}, u ≤ T → radialCoverTip y.1.W u = radialCoverTip y'.1.W u := fun hu => N40_2Cor.coverTip_congr (h1.mono (Iic_subset_Iic.2 hu))
  intro t ht0 htT hΩ N hN e he0
  rw [← htip htT.le] at hΩ hN
  have hTt : (0:ℝ) < T - t := sub_pos.2 (by exact_mod_cast htT)
  obtain ⟨n, c, δ, η, ε, β, a, b, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := h t ht0 htT hΩ N hN (min e (T - t)) (lt_min he0 hTt)
  have m1 := min_le_left e ((T:ℝ) - t)
  have m2 := min_le_right e ((T:ℝ) - t)
  have hbT : ∀ {x : ℝ}, x ≤ b → x.toNNReal ≤ T := fun hx => Real.toNNReal_le_iff_le_coe.2 (by linarith)
  have hab : a ≤ b := (c7.trans c8).le
  refine ⟨n, c, δ, η, ε, β, a, b, c1, c2, c3, c4, c5, c6, c7, c8, by linarith, by linarith, ?_, c12, ?_⟩
  · rw [← hcov (hbT hab)]; exact c11.trans_le m1
  · have hsub : ball c (ε : ℝ) ⊆ points (win (D \ K)) := by
      have h3 : ball c (ε : ℝ) ⊆ D \ K := fun z hz => ⟨hΩD (c4 hz).2, disjoint_left.1 hΩK (c4 hz).2⟩
      exact interior_maximal h3 isOpen_ball
    rw [← ray_congr (off_le K) (by exact_mod_cast c3) hsub c12 h2]
    have e1 : (Curve.ofFun fun u => pt (radialTip y'.1.W (a + (b - a) * u).toNNReal)) = Curve.ofFun fun u => pt (radialTip y.1.W (a + (b - a) * u).toNNReal) := by
      refine N46_1.ofFun_congr fun u hu => ?_
      rw [htip (hbT (by nlinarith [hu.1, hu.2]))]
    rw [e1]; exact c13

/-- The clause for a smaller open set gives the clause. -/
theorem clause_mono {k s : ℝ} {Ω Ω' : Set ℂ} (h : Ω' ⊆ Ω) {Z : ℕ → ℂ} {W : Angle} {φ : Fld dWin} {t : ℝ≥0} (hc : Clause k s Ω' Z W φ t) : Clause k s Ω Z W φ t := by
  intro N hN e he
  obtain ⟨n, c, δ, η, ε, β, a, b, c1, c2, c3, c4, c5⟩ := hc N hN e he
  exact ⟨n, c, δ, η, ε, β, a, b, c1, c2, c3, c4.trans (inter_subset_inter_right _ h), c5⟩

end IGBlueprint.Lib.N79_1Fof
