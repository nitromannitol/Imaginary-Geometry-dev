import IGBlueprint.Lib.N65_4FinVis
import IGBlueprint.Lib.N65_4FinCdn
import IGBlueprint.Lib.N59_1FinTrkEnd

/-!
# Node 65.4: the flow stage of a turned strand

`Stand`: the position behind a cut with the angle of `ct`: the chart `F` of the simple stem `q` in the half-plane, with its data. `Stand.flow0`: a strand with the
angle `φ`, turned to the side `σ` from `ct`, is a flow stage `Flow0` on the whole time interval. The strand does not visit the bank `σ` of the stem (`Vis`), and the
chart is injective on the other bank (`no_two`), so its image is a simple curve. `exists_clk'` is `exists_clk` of 59.1 without a condition on the end of the walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N42_1Fin (Reg Fit Geo turnW pole_not_half realPt_ne_pole side_unique)
open IGBlueprint.Lib.N7_3Fin (realPt_inj)
open IGBlueprint.Lib.N62_8Fin (Sample)
open QuantumZipper (Hbar)

/-- **The clock of a flow stage**, when the life is finite in case the walk goes on behind it. -/
theorem exists_clk' {A : Curve} {G : SphereMap} {X : Stage} {t₀ t₁ : ℝ} {v : Word} (hA : A.Simple) (hfin : t₁ < 1 → X.life ≠ ⊤) (h0 : 0 ≤ t₀)
    (h01 : t₀ < t₁) (h1 : t₁ ≤ 1) (hX : Reg v X) (hl : 0 < X.life) (hc : ContinuousOn G (closure half)) (hi : InjOn G X.path.trace)
    (h : X.path.map G = A.part t₀ t₁) : ∃ κ, Clk A G X t₀ t₁ κ := by
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hX hl 0
  obtain ⟨φ, hφ⟩ := map_param hA h0 h01 h1 (hc.mono (N4_1.trace_path_subset hX.gen)) hi (reg_simple hX hl) h
  have h01' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsurj : ∀ t : ℝ, ∃ s, t ∈ Icc t₀ t₁ → s ∈ Icc (0 : ℝ) 1 ∧ φ s = t := fun t => by
    by_cases ht : t ∈ Icc t₀ t₁
    · obtain ⟨s, h2, h3⟩ := hφ.surj ht; exact ⟨s, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose ψ hψ using hsurj
  have hlt : ∀ t ∈ Ico t₀ t₁, ψ t ∈ Ico (0 : ℝ) 1 := fun t ht => by
    obtain ⟨h2, h3⟩ := hψ t ⟨ht.1, ht.2.le⟩
    refine ⟨h2.1, h2.2.lt_of_ne fun e => ht.2.ne ?_⟩
    rw [← h3, e, hφ.one]
  have hend : A.run t₁ = G X.endPoint := by
    rw [← hφ.one, hφ.run 1 h11, path_one hX.gen]
  set κ : ℝ → ℝ≥0 := fun t => if t < t₁ then τ (ψ t) else X.life.toNNReal with hκ
  have k1 : ∀ t ∈ Ico t₀ t₁, κ t = τ (ψ t) := fun t ht => ite_eq_left ht.2
  have k2 : κ t₁ = X.life.toNNReal := ite_eq_right (lt_irrefl _)
  have hlt' : ∀ t ∈ Ico t₀ t₁, (κ t : ℝ≥0∞) < X.life := fun t ht => by rw [k1 t ht]; exact R.lt _ (hlt t ht)
  have cases : ∀ t ∈ Icc t₀ t₁, t < 1 → t ∈ Ico t₀ t₁ ∨ (t = t₁ ∧ t₁ < 1) := fun t ht h2 => by
    rcases ht.2.lt_or_eq with e | e
    exacts [Or.inl ⟨ht.1, e⟩, Or.inr ⟨e, e ▸ h2⟩]
  refine ⟨κ, h0, h01, h1, fun s hs t ht hst ht1 => ?_, ?_, hlt', fun t ht ht1 => ?_, fun t ht ht1 => ?_, fun T hT => ?_, hend⟩
  · have hs' : s ∈ Ico t₀ t₁ := ⟨hs.1, hst.trans_le ht.2⟩
    rcases cases t ht ht1 with h2 | ⟨h2, h3⟩
    · rw [k1 s hs', k1 t h2]
      refine R.mono (hlt s hs') (hlt t h2) ?_
      by_contra hc
      have h4 := hφ.mono.monotoneOn (hψ t ht).1 (hψ s hs).1 (not_lt.1 hc)
      rw [(hψ t ht).2, (hψ s hs).2] at h4
      exact absurd hst (not_lt.2 h4)
    · rw [h2, k2]
      have h4 := hlt' s hs'
      rw [← ENNReal.coe_toNNReal (hfin h3)] at h4
      exact ENNReal.coe_lt_coe.1 h4
  · have h2 : t₀ ∈ Ico t₀ t₁ := ⟨le_rfl, h01⟩
    rw [k1 _ h2, ← R.zero]
    congr 1
    exact hφ.mono.injOn (hψ t₀ ⟨le_rfl, h01.le⟩).1 h01' ((hψ t₀ ⟨le_rfl, h01.le⟩).2.trans hφ.zero.symm)
  · rcases cases t ht ht1 with h2 | ⟨h2, h3⟩
    · exact (hlt' t h2).le
    · rw [h2, k2, ENNReal.coe_toNNReal (hfin h3)]
  · rcases cases t ht ht1 with h2 | ⟨h2, h3⟩
    · rw [k1 t h2, ← hrun _ (hlt t h2), ← hφ.run _ (hψ t ht).1, (hψ t ht).2]
    · rw [h2, k2, hend]; unfold Stage.endPoint; rw [ite_eq_right (hfin h3)]
  · obtain ⟨u, hu, rfl⟩ := R.surj T hT
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
    have h2 : φ u ∈ Ico t₀ t₁ := by
      constructor
      · rw [← hφ.zero]; exact hφ.mono.monotoneOn h01' hu' hu.1
      · rw [← hφ.one]; exact hφ.mono hu' h11 hu.2
    refine ⟨φ u, h2, ?_⟩
    rw [k1 _ h2]
    congr 1
    exact hφ.mono.injOn (hψ _ ⟨h2.1, h2.2.le⟩).1 hu' (hψ _ ⟨h2.1, h2.2.le⟩).2

/-- The position behind a cut. -/
structure Stand (k : ℝ) (b : Steps) (r : ℝ) (ct : BoundaryTurn) (F : SphereMap) (q : Curve) (w : Word) (l : ℝ) (h ω : HField) (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  fit : Fit k (b.moved r) [ct] F q w l
  eq : ∀ z ∈ Hbar, pt (f z) = translate (r : ℂ) (F (pt z))
  plate : Plate f θ
  tame : ∀ e, FarTame e f θ
  fld : h = coordField hWin f θ (chi k) ω

namespace Stand

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {ct : BoundaryTurn} {F : SphereMap} {q : Curve} {w : Word} {l φ : ℝ} {h ω : HField}
  {f : ℂ → ℂ} {θ : ℂ → ℝ} {σ : Side} {X : Stage}

/-- The stem in the plane of the walk. -/
abbrev stem (r : ℝ) (q : Curve) : Curve := q.map (translate (r : ℂ))
/-- The walk. -/
abbrev walk (r : ℝ) (F : SphereMap) (X : Stage) : Curve := X.path.map (translate (r : ℂ) ∘ F)

theorem stem_trace {r : ℝ} (hq : q.trace ⊆ closure half) : (stem r q).trace = translate (r : ℂ) '' q.trace :=
  (N7_3Fin.map_facts hq (N5_2.continuous_translate _).continuousOn).2.2

variable (H : Stand k b r ct F q w l h ω f θ)
include H

/-- **The strand does not visit the bank `σ` of the stem.** -/
theorem off_bank (hk : flowing k) (hX : Reg (turnW k w (φ - l)) X) (hV : Vis k σ (turnW k w (φ - l)) X) (hφ : 0 ≤ σ.sign * (φ - ct.θ)) {x : ℝ}
    (hx : x ∈ σ.ray) (hm : realPt x ∈ X.path.trace) : F (realPt x) ∉ q.trace := by
  intro hq
  obtain ⟨t, ht, he⟩ := N62_8Fin.trace_time hX.gen hm
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne bot_le fun h0 => N7_2Fin.ray_ne hx ?_
    have h1 : X.η 0 = 0 := hX.gen.1.1
    rw [← h0, h1] at he
    exact_mod_cast he.symm
  obtain ⟨h1, h2⟩ := hV.visit ht0 ht hx he
  have hv := N42_1Fin.turnW_ordered (k := k) H.fit.ord (φ - l)
  have h3 : x ∉ w.marks := fun hm => h1 (N42_1Fin.site_of_mark hv hx (by rw [N42_1Fin.turnW_marks]; exact hm))
  exact absurd ((H.fit.hidden hk.1 (List.mem_singleton_self ct) hx h3 hq).trans (turnW_more hk hφ x)) (not_le.2 h2)

/-- Two real points on one side of the root do not have the same image on the stem. -/
theorem no_two (hq : q.Nontrivial) {x y : ℝ} (hxy : x < y) (h0 : (0 : ℝ) ∉ Ioo x y) (hx : F (realPt x) ∈ q.trace) (e : F (realPt x) = F (realPt y)) : False := by
  have hG := H.fit.geo
  have hqp : ∀ u ∈ Icc (0 : ℝ) 1, q.run u ≠ pole := fun u hu he => hG.fin (he ▸ mem_image_of_mem _ hu)
  set Q : ℝ → ℂ := fun u => value (q.run u) + r with hQ
  have hQp : ∀ u ∈ Icc (0 : ℝ) 1, pt (Q u) = translate (r : ℂ) (q.run u) := fun u hu => by
    have h1 := N17_2Chart.pt_value (hqp u hu)
    conv_rhs => rw [← h1]
    rfl
  have key : ∀ z ∈ Hbar, f z ∈ Q '' Icc 0 1 ↔ F (pt z) ∈ q.trace := fun z hz => by
    constructor
    · rintro ⟨u, hu, h1⟩
      have h2 := congrArg pt h1
      rw [hQp u hu, H.eq z hz] at h2
      exact ⟨u, hu, N5_2L.translate_injective _ h2⟩
    · rintro ⟨u, hu, h1⟩
      refine ⟨u, hu, OnePoint.coe_injective (?_ : pt (Q u) = pt (f z))⟩
      rw [hQp u hu, H.eq z hz, h1]
  have hf : ∀ x : ℝ, pt (f x) = translate (r : ℂ) (F (realPt x)) := fun x => H.eq x (real_mem x)
  refine N65_4Fin.no_two (q := Q) H.plate ?_ (fun u hu v hv he => ?_) ?_ ?_ (fun z hz hm => ?_) (fun t => ?_) hxy h0 ((key x (real_mem x)).2 hx) ?_
  · refine ContinuousOn.add (fun u hu => ?_) continuousOn_const
    have h1 : ContinuousAt value (q.run u) := N4_5.continuousAt_value (hqp u hu)
    exact (h1.comp (N17_2Window.continuous_run q).continuousAt).continuousWithinAt
  · refine hG.simple hq hu hv (N5_2L.translate_injective (r : ℂ) ?_)
    rw [← hQp u hu, ← hQp v hv, he]
  · have h1 : q.run 0 = pt 0 := hG.start
    show (value (q.run 0) + r).im ≤ 0
    rw [h1]; show ((0 : ℂ) + r).im ≤ 0; simp
  · refine OnePoint.coe_injective (?_ : pt (Q 1) = pt (f 0))
    rw [hQp 1 ⟨zero_le_one, le_rfl⟩, H.eq 0 (by show (0 : ℝ) ≤ (0 : ℂ).im; simp)]
    exact congrArg _ hG.tip.symm
  · exact (hG.up ⟨z, hz, rfl⟩).2 ((key z (show (0 : ℝ) ≤ z.im from le_of_lt hz)).1 hm)
  · rw [key t (real_mem t)]
    by_cases ht : t = 0
    · rw [ht]; left
      show F (pt ((0 : ℝ) : ℂ)) ∈ _
      rw [Complex.ofReal_zero, hG.tip]; exact N15_8Fin.finish_mem q
    · obtain ⟨s, hs⟩ := N19_2.exists_side ht
      refine (hG.bd s t hs).imp id ?_
      rintro ⟨y, -, h1⟩
      have h2 := hf t
      rw [h1, translate_real] at h2
      rw [show f t = ((y + r : ℝ) : ℂ) from OnePoint.coe_injective h2, Complex.ofReal_im]
  · refine OnePoint.coe_injective (?_ : pt (f x) = pt (f y))
    rw [hf x, hf y, e]

/-- **The chart is injective on the turned strand.** -/
theorem inj (hk : flowing k) (hX : Reg (turnW k w (φ - l)) X) (hV : Vis k σ (turnW k w (φ - l)) X) (hφ : 0 ≤ σ.sign * (φ - ct.θ)) (hq : q.Nontrivial) :
    InjOn (translate (r : ℂ) ∘ F) X.path.trace := by
  have hsub := N4_1.trace_path_subset hX.gen
  have hU := Hull.of_geo H.fit.geo
  refine (N5_2L.translate_injective _).comp_injOn fun p hp p' hp' he => ?_
  by_cases hm : F p ∈ q.trace
  swap
  · exact hU.inj_free (hsub hp) (hsub hp') he hm
  have real : ∀ p ∈ X.path.trace, F p ∈ q.trace → ∃ x : ℝ, p = realPt x ∧ x ∉ σ.ray := fun p hp hm => by
    rcases N7_3Fin.closed_cases (hsub hp) with h1 | h1 | ⟨x, rfl⟩
    · exact absurd hm (hU.up h1).2
    · rw [h1, hU.inf] at hm; exact absurd hm hU.fin
    · exact ⟨x, rfl, fun hx => H.off_bank hk hX hV hφ hx hp hm⟩
  obtain ⟨x, rfl, hx⟩ := real p hp hm
  obtain ⟨x', rfl, hx'⟩ := real p' hp' (he ▸ hm)
  have hx1 : σ.sign * x ≤ 0 := not_lt.1 hx
  have hx1' : σ.sign * x' ≤ 0 := not_lt.1 hx'
  rcases lt_trichotomy x x' with h1 | h1 | h1
  · refine (H.no_two hq h1 (fun h2 => ?_) hm he).elim
    cases σ <;> simp only [Side.sign] at hx1 hx1' <;> linarith [h2.1, h2.2]
  · rw [h1]
  · refine (H.no_two hq h1 (fun h2 => ?_) (he ▸ hm) he.symm).elim
    cases σ <;> simp only [Side.sign] at hx1 hx1' <;> linarith [h2.1, h2.2]

/-- **The turned strand is a flow stage.** -/
theorem flow0 (hk : flowing k) (hT : Tested k C (turnW k w (φ - l)) X (shift h (φ * chi k))) (hV : Vis k σ (turnW k w (φ - l)) X)
    (hφ : 0 ≤ σ.sign * (φ - ct.θ)) (hq : q.Nontrivial) : (walk r F X).trace ⊆ closure half ∧ (stem r q).finish = (walk r F X).start ∧
      ∃ κ, Flow0 k C b φ r (shift ω (φ * chi k)) (stem r q) (walk r F X) 0 1 F q.trace w l f θ X κ := by
  have hG := H.fit.geo
  have hU := Hull.of_geo hG
  have hsub := N4_1.trace_path_subset hT.reg.gen
  have hc : ContinuousOn (translate (r : ℂ) ∘ F) (closure half) := (N5_2.continuous_translate _).comp_continuousOn hG.cont
  have hi := H.inj hk hT.reg hV hφ hq
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hsub hc
  have hA : (walk r F X).Simple := N61_4Fin.map_simple hsub hc hi (reg_simple hT.reg hT.life)
  have h0 : (walk r F X).start = translate (r : ℂ) (F (pt 0)) := by rw [m1, N4_3Start.path_start hT.reg.gen]; rfl
  have hs := (N7_3Fin.map_facts hG.sub (N5_2.continuous_translate (r : ℂ)).continuousOn).2.1
  obtain ⟨κ, hκ⟩ := exists_clk' hA (fun h => absurd h (lt_irrefl _)) le_rfl one_pos le_rfl hT.reg hT.life hc hi (N1_1.part_zero_one _).symm
  refine ⟨?_, by rw [hs, h0, hG.tip], κ, hk, ⟨hU, H.fit.ord, H.fit.vis, fun s x hx hm y he hn => moved_change (H.fit.mrk s x hx hm y he hn), H.eq,
    H.plate, H.tame, fun z => ?_, h0⟩, ?_, hκ, hA, hi⟩
  · rw [m3]
    rintro _ ⟨p, hp, rfl⟩
    exact N59_1Fin.translate_closure r (hU.maps (hsub hp))
  · have e1 : ((walk r F X).part 0 0).trace ⊆ (stem r q).trace := by
      rw [N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton, singleton_subset_iff, stem_trace hG.sub]
      show (walk r F X).start ∈ _
      rw [h0, hG.tip]
      exact mem_image_of_mem _ (N15_8Fin.finish_mem q)
    rw [union_eq_self_of_subset_right e1, stem_trace hG.sub, mem_translate]
  · have e2 : coordField hWin f θ (chi k) (shift ω (φ * chi k)) = shift h (φ * chi k) := by
      rw [H.fld]
      exact N42_1Fin.Conf.pull_shift ⟨H.plate.hol, H.plate.inj, H.plate.up⟩ (continuousOn_const.mul H.plate.lift.1) _ _
    rw [e2]; exact hT

end Stand

end IGBlueprint.Lib.N65_4Fin
