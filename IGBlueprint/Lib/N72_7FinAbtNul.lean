import IGBlueprint.Lib.N72_7FinAbtHol
import IGBlueprint.Lib.N72_7FinAbtDefs
import IGBlueprint.Lib.N72_3FinMet
import IGBlueprint.Lib.N72_4FinAsm
import IGBlueprint.Lib.N72_4FinGeo

/-!
# Node 72.7, `AbtNul`

`hole_after`: the path after the collision leaves holes at its root (`hole_ae`, strong Markov property). `wall_up`: if points of the open half-plane on the left wall did
not come up to its end, the wall would end with a piece of the line, and the path would visit all of it. `abtNul`: **`AbtNul`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N60_4Fin (turnBy turnBy_pt turnBy_cont)
open _root_.IGBlueprint.Lib.N21_3 (Cset)

/-- A turn of the disk does not change the holes. -/
theorem hole_turn {c : ℝ} {u : Radial} (hA : AllGen u.W) (hC : u ∈ Cset) (h : Hole (nor c u).W) : Hole u.W := by
  have hW : (nor c u).W = (N68_3Fin.rot (-u.W 0) u).W := nor_W hC
  have h0 : (nor c u).W 0 = 0 := by rw [hW]; show -u.W 0 + u.W 0 = 0; ring
  intro ε hε
  obtain ⟨y, hy, h1⟩ := h ε hε
  refine ⟨y, hy, fun t he => h1 t ?_⟩
  rw [h0, hW]
  have h2 : (N68_3Fin.rot (-u.W 0) u).tip t = cis (-u.W 0) * radialTip u.W t := N68_3Fin.rot_tip hA _ t
  refine h2.trans ?_
  rw [he, ← N21_1.cis_add]; congr 1; ring

/-- **The path after the collision leaves holes at its root.** -/
theorem hole_after {p : ConeProfile} (hp : Fit p) (hc : crit p.K < p.c) : ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → Hole (r.rest (T p r)).W := by
  have hP : IsProbabilityMeasure (radial p.K (-p.b / √p.K) (markedWord p)) := prob_rad hp
  have hP' : IsProbabilityMeasure (rad p) := hP
  have ho := marked_ordered hp.1
  have h72 := ae_all used72 hp
  have hR : ∀ᵐ f ∂radial p.K (-p.b / √p.K) (.one 0 0 p.c), Hole f.W := by
    have := hole_ae (K := p.K) (c := p.c) (μ := -p.b / √p.K) (w := 0) hp.1.1 hc hp.2.2
    unfold OneRadial at this
    rwa [add_zero] at this
  have hk : ¬ (markedWord p).killed := fun hk => by
    obtain ⟨r, h2, h3⟩ := (h72.and (N21_1Pair.ae_radial_valid_all (μ := -p.b / √p.K) (hK0 hp) ho)).exists
    have := h3.2.2 hk
    rw [h2.1.life] at this
    exact ENNReal.top_ne_zero this
  obtain ⟨N₀, hN₁, hN₂, hN₃⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have hM : ∀ᵐ r ∂rad p, (T p r : ℝ≥0∞) < r.life → r.record (markedWord p) (T p r) ∈ {z : Rec | Fsd p.c z.2.2} →
      (r.record (markedWord p) (T p r), r.rest (T p r)) ∉ {x : Rec × Radial | nor p.c x.2 ∈ N₀} := by
    have h2 := (N21_1Pair.radialMarkov_all (μ := -p.b / √p.K) (hK0 hp) ho _ (N72_4Fin.recordStop_T used72 hp)).2
    refine ae_imp_of_ae_restrict (giv_out h2 (((measurable_nor _).comp measurable_snd) hN₂) fun z hz => ?_)
    exact nor_ae (hK0 hp) (N72_3Fin.low hp) hz hN₂.compl (measure_eq_zero_iff_ae_notMem.1 hN₃)
  filter_upwards [h72, hM, N21_1Parts.ae_live_cut (μ := -p.b / √p.K) (hK0 hp) ho hk] with r ⟨a2, a3⟩ a4 a5 hf
  have hl : (T p r : ℝ≥0∞) < r.life := by rw [a3.life]; exact ENNReal.coe_lt_top
  have h1 := a4 hl (fsd_cut (a5 _ hl).1 hf)
  have h3 : Hole (nor p.c (r.rest (T p r))).W := by
    by_contra h; exact h1 (hN₁ h)
  exact hole_turn (N28_1Fin.allGen_shift a3.gen _)
    ⟨a2.contW.comp (continuous_const.add continuous_id), fun i => (a2.contV i).comp (continuous_const.add continuous_id)⟩ h3

/-- **Points above the line on the left wall come up to its end.** -/
theorem wall_up {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber} (hw : Whole r) (h : Root K e r Y Z q V) (hH : Hole r.W) :
    realPt 0 ∈ closure ((Z .left).trace ∩ half) := by
  by_contra hn
  obtain ⟨-, hS, hB, -⟩ := h.walls .left
  have hst := (h.walls .left).1
  set A := Z .left with hAd
  have cA : Continuous A.run := N17_2Window.continuous_run A
  have hfin : A.run 1 = realPt 0 := h.endL
  have m0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  -- the end of the wall lies on the line
  obtain ⟨t₀, ht₀, h1⟩ : ∃ t₀ ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc t₀ 1, A.run t ∉ half := by
    have h2 : ∀ᶠ t in 𝓝 (1:ℝ), A.run t ∈ (closure (A.trace ∩ half))ᶜ :=
      cA.continuousAt.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds (by rw [hfin]; exact hn))
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    refine ⟨max (1/2) (1 - δ/2), ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩, fun t ht hh => ?_⟩
    have h4 := (le_max_left _ _).trans ht.1
    have h5 := (le_max_right _ _).trans ht.1
    refine h3 t ?_ (subset_closure ⟨⟨t, ⟨by linarith, ht.2⟩, rfl⟩, hh⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.2]
  have hI : ∀ {t : ℝ}, t ∈ Icc t₀ 1 → t ∈ unitInterval := fun ht => ⟨ht₀.1.le.trans ht.1, ht.2⟩
  have hreal : ∀ t ∈ Icc t₀ 1, ∃ s : ℝ, A.run t = realPt s := fun t ht => by
    have h2 : A.run t ∈ closure half := h.sub (hB ⟨t, hI ht, rfl⟩)
    have h3 : A.run t ∈ frontier half := by
      rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨h2, h1 t ht⟩
    rcases N17_2Far.frontier_half_cases h3 with h4 | h4
    · have h5 := hS (hI ht) m0 (h4.trans hst.symm)
      exact absurd (h5 ▸ ht.1) (not_le.2 ht₀.1)
    · exact h4
  let g : ℝ → ℝ := fun t => (value (A.run t)).re
  have hg : ∀ t ∈ Icc t₀ 1, A.run t = realPt (g t) := fun t ht => by
    obtain ⟨s, hs⟩ := hreal t ht
    show _ = realPt (value (A.run t)).re
    rw [hs]; rfl
  have cg : ContinuousOn g (Icc t₀ 1) := fun t ht => by
    obtain ⟨s, hs⟩ := hreal t ht
    have h2 : ContinuousAt value (A.run t) := by rw [hs]; exact SphereRiemann.continuousAt_value _
    exact (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp h2 cA.continuousAt)).continuousWithinAt
  have hg1 : g 1 = 0 := by show (value (A.run 1)).re = 0; rw [hfin]; rfl
  have hq := h.foot
  have hpos : 0 < g t₀ := by
    have h2 := hg t₀ ⟨le_rfl, ht₀.2.le⟩
    rcases h.real .left t₀ ht₀ ⟨_, h2.symm⟩ with ⟨j, hj, s, hs, h3⟩ | ⟨-, -, h3⟩
    · have h4 : realPt s = realPt (g t₀) := h3.trans h2
      have h5 : s = g t₀ := by have := OnePoint.coe_injective h4; exact_mod_cast this
      have h6 : (1:ℝ) ≤ j := by exact_mod_cast hj
      rw [← h5]; linarith [hs.1]
    · refine lt_of_le_of_ne h3.1 fun h4 => ?_
      have h5 : A.run t₀ = A.run 1 := by rw [h2, hfin]; exact congrArg realPt h4.symm
      exact ht₀.2.ne (hS (hI ⟨le_rfl, ht₀.2.le⟩) m1 h5)
  -- the path visits this piece
  have hF : 0 < fullTurn := by unfold fullTurn; positivity
  obtain ⟨y, hy, h2⟩ := hH (fullTurn * g t₀) (mul_pos hF hpos)
  obtain ⟨t, ht, h3⟩ := intermediate_value_Icc' ht₀.2.le cg (show y / fullTurn ∈ Icc (g 1) (g t₀) by
    rw [hg1]; exact ⟨div_nonneg hy.1.le hF.le, (div_le_iff₀ hF).2 (by rw [mul_comm]; exact hy.2.le)⟩)
  have h4 : realPt (y / fullTurn) ∈ Y.trace := hB ⟨t, hI ht, by rw [hg t ht, h3]⟩
  have hY : ContinuousOn ConeCollision.raw Y.trace := h.cont.mono h.cover
  have hc := turnBy_cont (cis (r.W 0)) (N60_2Fin.cis_ne _)
  have hE : (fun z => pt (cis (r.W 0) * value (ConeCollision.raw z))) = turnBy (cis (r.W 0)) ∘ ConeCollision.raw := by
    funext z
    obtain ⟨x, hx⟩ : ∃ x : ℂ, ConeCollision.raw z = pt x := by
      unfold ConeCollision.raw; split_ifs <;> exact ⟨_, rfl⟩
    show _ = turnBy _ (ConeCollision.raw z)
    rw [hx]; rfl
  have h5 : turnBy (cis (r.W 0)) (ConeCollision.raw (realPt (y / fullTurn))) ∈ r.path.trace := by
    rw [← h.path, hE]
    unfold Curve.map
    rw [N5_2.trace_ofFun ((hc.comp_continuousOn hY).comp (N17_2Window.continuous_run Y).continuousOn fun u hu => ⟨u, hu, rfl⟩)]
    obtain ⟨u, hu, e⟩ := h4
    exact ⟨u, hu, by show turnBy _ (ConeCollision.raw (Y.run u)) = _; rw [e]⟩
  have h6 : ConeCollision.raw (realPt (y / fullTurn)) = pt (cis y) := by
    refine (raw_pt _).trans (congrArg pt ?_)
    unfold cis
    congr 1
    have : (fullTurn : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
    push_cast; field_simp
  rw [h6, turnBy_pt, ← N21_1.cis_add, path_def, N5_2.trace_ofFun hw.cont_path] at h5
  obtain ⟨u, -, h7⟩ := h5
  unfold pathF at h7
  split_ifs at h7 with h8
  · exact h2 _ (OnePoint.coe_injective h7)
  · have h9 := OnePoint.coe_injective h7
    exact N60_2Fin.cis_ne _ h9.symm

/-- **`AbtNul`.** -/
theorem abtNul : AbtNul := by
  intro p hp hc
  filter_upwards [pairStep p hp _ (hole_after hp hc), pairStep p hp _ (ae_good used72 hp)] with x h1 h2 hf _ d hd _ hR
  have hG := h2 hf
  have hs := hG.sound
  have hw : Whole x.1 := ⟨hs.life, hs.valid, hs.zero, hs.cont⟩
  have hF : N72_4Fin.Fut p (N72_4Fin.fut p x) d := N72_4Fin.fut_of_record hd hR rfl rfl rfl
  exact wall_up (N61_2Fin.whole_rest hw hs.gen _) (N72_4Fin.root_u hF) (h1 hf)

end IGBlueprint.Lib.N72_7Fin.Abt
