import IGBlueprint.Lib.N72_8FinBktRgt
import IGBlueprint.Lib.N72_8FinMirTst
import IGBlueprint.Lib.N72_8FinMirLaw
import IGBlueprint.Lib.N65_4FinTrn
import IGBlueprint.Lib.N62_5FinVie
import IGBlueprint.Lib.N63_3FinNmp
import IGBlueprint.Lib.N72_8FinFscDefs
import IGBlueprint.Lib.ExtYuFlip

/-!
# Node 72.8, `BackTurn`: the mirror

`come_mir`: `Come` under the mirror. `flip_targ`: the field seen from `m` and from `-m`. `ae_arr`: a program which reaches the line below `-m` (`ArrivesL`) is in the mirror a program which
reaches the line beyond `m` (`Arrives`). `left_come`: so `right_come` holds on the left side, and the new strand lies in the given full set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Bkt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N1_1 (reflStage mirror_mirror)
open IGBlueprint.Lib.N8_4Fin (mir mir_mir mirror_real)
open IGBlueprint.Lib.N9_4Fin (mir_trace mir_run)
open IGBlueprint.Lib.N43_3Fin (flip sigma_H)
open IGBlueprint.Lib.N63_6Fin (mst mst_valid mem_mst)
open IGBlueprint.Lib.N65_4Fin (LaunchAt)
open IGBlueprint.Lib.N72_8Fin.Mi
open IGBlueprint.Lib.N72_8Fin.Fsc (ArrivesL)
open IGBlueprint.Lib.N72_7Fin.Fot (up cu Arrives)

variable {k θ m : ℝ} {b : Steps} {u : BoundaryPlan} {s : Side} {h : HField}

theorem targ_mir (z : Sph) : targetMap m (mirror z) = mirror (targetMap (-m) z) := by
  have h1 := N63_3Fin.target_mirror .left m (mirror z)
  rw [show -(Side.left.sign * m) = m by simp [Side.sign]] at h1
  rw [h1]
  show mirror (targetMap (-m) (mirror (mirror z))) = _
  rw [mirror_mirror]

/-- **The mirror changes the target.** -/
theorem flip_targ (hm : 0 < m) (h : HField) : flip (targetField k m (flip h)) = targetField k (-m) h := by
  have h1 := N62_6Fin.flip_pull (N62_5Fin.conf_coord hm.ne').1 (N62_5Fin.conf_coord (neg_ne_zero.2 hm.ne')).1
    (g := fun z => -chi k * targetArgument m z) (g' := fun z => -chi k * targetArgument (-m) z)
    (continuousOn_const.mul N33_1FinBd.cont_targetArgument) (continuousOn_const.mul N33_1FinBd.cont_targetArgument) (fun z hz => ?_) (fun z hz => ?_) (flip h)
  · rw [N43_3Fin.flip_flip] at h1
    exact h1.symm
  · have hz' := sigma_H hz
    rw [N33_1FinBd.coord_target hz, N33_1FinBd.coord_target hz']
    have h2 : (z : ℂ) ≠ m := N44_2Fin.H_ne hz m
    have h3 : -(m : ℂ) + z ≠ 0 := fun h0 => h2 (by linear_combination h0)
    have h4 : star z ≠ m := fun h0 => h2 (by have := congrArg star h0; rw [star_star] at this; rw [this]; simp)
    rw [star_div₀, star_mul', star_add, star_neg, star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    rw [mul_neg, neg_div, neg_neg, neg_mul, ← sub_eq_add_neg, neg_add_eq_sub, ← neg_sub z (m : ℂ), div_neg, neg_div]
  · have hz2 : (z - m : ℂ) ∈ H := by show 0 < (z - m : ℂ).im; have h0 : 0 < z.im := hz; simpa using h0
    have h2 := N43_3Fin.arg_sigma hz2
    have h3 : -star z + (m : ℂ) = -star (z - (m : ℂ)) := by simp; ring
    unfold targetArgument
    rw [h3, h2, ite_eq_right (not_lt.2 hm.le), ite_eq_left (neg_lt_zero.2 hm)]
    push_cast
    rw [← sub_eq_add_neg]; ring

theorem mP_up (u : BoundaryPlan) (θ : ℝ) (s : Side) : mP (up u θ s) = up (mP u) (-θ) s.opp := by
  show List.map mT (u ++ [foreverTurn θ s]) = _
  rw [List.map_append]; rfl

theorem part_mir' (c : Curve) (a b : ℝ) : (mir c).part a b = mir (c.part a b) := ExtYu.mc_part c a b

/-! ### `Come` in the mirror -/

theorem come_mir {C D : Outward} {T : ℝ≥0} {y q : ℝ} {P : Curve} (ht : Tw C D) (hE : LaunchAt k (-θ) (Syn k) C)
    (hreg : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (C.state.strand k (-θ)).life → 0 ≤ ((C.state.strand k (-θ)).η t).im)
    (h : Come k (-θ) m .left C T (-y) (-q) (mir P)) : Come k θ m .right D T y q P := by
  have hd : C.state.done = false := h.run.1
  obtain ⟨l1, l2, l3⟩ := ht.live hd
  have etn : D.state.turn k θ = (C.state.turn k (-θ)).swap := by have := ht.turn (k := k) hd (-θ); rwa [neg_neg] at this
  have est : D.state.strand k θ = reflStage (C.state.strand k (-θ)) := by
    have h1 : sampleStage (k, (C.state.turn k (-θ)).swap, flip (shift C.state.h (-θ * chi k))) = reflStage (C.state.strand k (-θ)) := eq_of_eqs (hE h.run)
    rw [← h1]
    show sampleStage (k, D.state.turn k θ, shift D.state.h (θ * chi k)) = _
    rw [etn, l3, N63_6Fin.flip_shift, neg_mul, neg_neg]
  have eη : ∀ t, (D.state.strand k θ).η t = -star ((C.state.strand k (-θ)).η t) := fun t => by rw [est]; rfl
  have eL : (D.state.strand k θ).life = (C.state.strand k (-θ)).life := by rw [est]; rfl
  have ech : ∀ z ∈ closure half, D.state.chart (mirror z) = mirror (C.state.chart z) := fun z hz => by
    rw [l1 (ExtYu.mem_mirror_Hbar.2 hz)]
    show mirror (C.state.chart (mirror (mirror z))) = _
    rw [mirror_mirror]
  have e1 : -(Side.left.sign * m) = m := by simp [Side.sign]
  have e2 : -(Side.right.sign * m) = -m := by simp [Side.sign]
  have ept : ∀ x : ℝ, realPt x = mirror (realPt (-x)) := fun x => by rw [mirror_real, neg_neg]
  refine ⟨?_, h.pos, by rw [eL]; exact h.lt, by rw [eη, h.tip]; simp, ?_, ?_, fun z hz hz' => ?_, ?_, fun t hT => ?_⟩
  · have := (ht.runs (k := k) (-θ)).2 h.run; rwa [neg_neg] at this
  · have := h.side; show 0 < Side.right.sign * y
    have h1 : 0 < Side.left.sign * -y := this
    simp only [Side.sign] at h1 ⊢; linarith
  · obtain ⟨ρ, hρ, h1⟩ := h.wt
    refine ⟨ρ, hρ, fun v hv => ?_⟩
    have h2 := h1 (-v) (by rw [show -v - -y = -(v - y) by ring, abs_neg]; exact hv)
    rw [etn, N5_4.cum_swap, ← abs_neg v]
    exact h2
  · rw [ht.past, mir_trace] at hz'
    obtain ⟨x, hx, e⟩ := hz'
    refine h.free (-z) (by simp only [Side.sign] at hz ⊢; linarith) ?_
    rw [← mirror_real, ← e, mirror_mirror]; exact hx
  · obtain ⟨x, hx, h1, h2⟩ := h.at_
    refine ⟨-x, by simp only [Side.sign] at hx ⊢; linarith, ?_, ?_⟩
    · rw [ept y, ech _ (N7_3Fin.realPt_mem _), h1, mirror_real]
    · rw [e1] at h2
      rw [e2, ← mirror_mirror (targetMap (-m) (realPt (-x))), ← targ_mir, mirror_real, neg_neg, h2, mirror_real, neg_neg]
  · have h1 := h.tr t hT
    rw [e1, mir_trace] at h1
    obtain ⟨p, hp, e⟩ := h1
    have h3 : pt ((D.state.strand k θ).η t) = mirror (pt ((C.state.strand k (-θ)).η t)) := by rw [eη, N1_1.mirror_pt]
    have h4 : ((t : ℝ≥0) : ℝ≥0∞) ≤ (C.state.strand k (-θ)).life := (ENNReal.coe_le_coe.2 hT).trans h.lt.le
    rw [e2, h3, ech _ (N8_4Fin.half_pt.2 (hreg t h4)), ← mirror_mirror (targetMap (-m) _), ← targ_mir, mirror_mirror, ← e, mirror_mirror]
    exact hp

/-! ### The old program in the mirror -/

theorem map_law (hb : b.valid) : b.law.map flip = (mst b).law :=
  N43_3Fin.law_flip hb (mst_valid hb) fun x _ => by show -b.value (- -x) = _; rw [neg_neg]

/-- `ae_twin`, also for the empty plan. -/
theorem ae_twin0 (hk : flowing k) (hb : b.valid) (hu : u = [] ∨ u.valid) (ha : b.permits k u) :
    ∀ᵐ h ∂b.law, Tw (Outward.result k b u h) (Outward.result k (mst b) (mP u) (flip h)) := by
  rcases hu with rfl | hu
  · refine ae_of_all _ fun h => ?_
    have h0 : ∀ (b : Steps) (g : HField), Outward.result k b [] g = Outward.atStage k b [] g 0 := fun b g => by
      unfold Outward.result
      rw [show Outward.count k b [] g = 0 from Nat.sInf_eq_zero.2 (Or.inl (Or.inr (Nat.zero_le _)))]
    show Tw (Outward.result k b [] h) (Outward.result k (mst b) [] (flip h))
    rw [h0, h0]
    exact tw_zero hb
  · exact ae_twin hk hb hu ha (mP_valid hu) (mP_permits ha)

theorem ae_fin (hk : flowing k) (hb : b.valid) (hu : u = [] ∨ u.valid) (ha : b.permits k u) :
    ∀ᵐ h ∂b.law, (Outward.result k b u h).state.done = true → (cu k b u h).finish = pole := by
  rcases hu with rfl | hu
  · refine ae_of_all _ fun h hd => absurd hd ?_
    have h0 : Outward.result k b [] h = Outward.atStage k b [] h 0 := by
      unfold Outward.result
      rw [show Outward.count k b [] h = 0 from Nat.sInf_eq_zero.2 (Or.inl (Or.inr (Nat.zero_le _)))]
    rw [h0]; exact Bool.false_ne_true
  · filter_upwards [ae_path hk hb hu ha] with h hP hd
    exact (hP.st _).dead hd

theorem ae_arr (hk : flowing k) (hb : b.valid) (hU : (up u θ s).valid) (ha : b.permits k (up u θ s)) :
    ∀ᵐ h ∂b.law, ∀ c q : ℝ, ArrivesL k b u θ s h m c q → Arrives k (mst b) (mP u) (-θ) s.opp (flip h) m c (-q) ∧
      cu k (mst b) (up (mP u) (-θ) s.opp) (flip h) = mir (cu k b (up u θ s) h) := by
  have hu : u = [] ∨ u.valid := by
    refine or_iff_not_imp_left.2 fun h0 => ⟨h0, fun i hi => hU.2.1 i (List.mem_append_left _ hi), fun i hi j hj => hU.2.2 i (List.mem_append_left _ hi) j (List.mem_append_left _ hj)⟩
  have hau : b.permits k u := fun i hi => ha i (List.mem_append_left _ hi)
  filter_upwards [ae_twin0 hk hb (Or.inr hU) ha, ae_twin0 hk hb hu hau, ae_fin hk hb hu hau] with h h1 h2 h3 c q ⟨a1, a2, a3, a4, ⟨c₀, hc₀, a5⟩, a6, a7⟩
  have e1 : cu k (mst b) (up (mP u) (-θ) s.opp) (flip h) = mir (cu k b (up u θ s) h) := by rw [← mP_up]; exact h1.past
  have e2 : cu k (mst b) (mP u) (flip h) = mir (cu k b u h) := h2.past
  refine ⟨⟨?_, by linarith, ?_, ⟨c₀, hc₀, ?_⟩, a6, fun t ht => ⟨fun h0 => ?_, fun y hy => ?_⟩⟩, e1⟩
  · rw [h2.done, ← Bool.not_eq_true]
    intro hd
    have h4 := h3 hd
    rw [← a5, N60_4Fin.part_finish] at h4
    exact (a7 c₀ hc₀).1 h4
  · rw [e1, mir_run, a4, mirror_real]
  · rw [e1, e2, part_mir', a5]
  · rw [e1, mir_run] at h0
    exact (a7 t ht).1 (by rw [← mirror_mirror (Curve.run _ t), h0]; rfl)
  · rw [e1, mir_run] at hy
    have h4 := (a7 t ht).2 (-y) (by rw [← mirror_mirror (Curve.run _ t), hy, mirror_real])
    linarith

/-- **`right_come` on the left side**, with the new strand in the full set `E`. -/
theorem left_come (hk : flowing k) (hk2 : 2 < k) (hb : b.valid) (hU : (up u θ s).valid) (ha : b.permits k (up u θ s)) (hθ : ∀ i ∈ u, θ - π < i.θ) (hm : 0 < m)
    (hF : ∀ y : ℝ, y ≤ -m → y ∉ b.changes ∧ b.reading k θ .left y = -2) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E)
    (hE' : ∀ w : Word, w.ready → ∀ᵐ q ∂coupled k w, (w, q) ∈ E) :
    ∀ᵐ h ∂b.law, ∀ c q : ℝ, ArrivesL k b u θ s h m c q → ∃ (b' : Steps) (V : BoundaryPlan) (n : ℕ) (T : ℝ≥0) (y : ℝ),
      V[(Outward.atStage k b' V (targetField k (-m) h) n).index]? = some (foreverTurn θ s) ∧ Path k b' V (targetField k (-m) h) ∧ (∀ n, LaunchAt k θ E (Outward.atStage k b' V (targetField k (-m) h) n)) ∧
        Come k θ m .right (Outward.atStage k b' V (targetField k (-m) h) n) T y q ((cu k b (up u θ s) h).part 0 c) := by
  have hU' := mP_valid hU
  have ha' := mP_permits ha
  rw [mP_up] at hU' ha'
  obtain ⟨b', v, hb', hlaw, hv, key⟩ := right_come (s := s.opp) (u := mP u) hk hk2 (mst_valid hb) hU' ha' (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      show -j.θ < -θ + π
      linarith [hθ j hj]) hm (fun y hy => by
      obtain ⟨h1, h2⟩ := hF (-y) (by linarith)
      refine ⟨fun h => h1 (mem_mst.1 h), ?_⟩
      rw [← h2]
      show -1 + Side.right.sign * (-b.value (-y) + -θ * chi k) / lam k = -1 + Side.left.sign * (b.value (-y) + θ * chi k) / lam k
      simp only [Side.sign]; ring)
  have eV : ∀ n, mP (up (v n) (-θ) s.opp) = up (mP (v n)) θ s := fun n => by rw [mP_up, neg_neg, opp2]
  -- all facts in the field of the new program
  have hall : ∀ᵐ g ∂b'.law, ∀ n, Path k b' (up (v n) (-θ) s.opp) g ∧ Path k (mst b') (up (mP (v n)) θ s) (flip g) ∧
      (∀ j, N59_1Fin.LaunchE k (Syn k) (up (v n) (-θ) s.opp) (Outward.atStage k b' (up (v n) (-θ) s.opp) g j)) ∧
      (∀ j, LaunchAt k (-θ) (Syn k) (Outward.atStage k b' (up (v n) (-θ) s.opp) g j)) ∧
      ∀ j, LaunchAt k θ E (Outward.atStage k (mst b') (up (mP (v n)) θ s) (flip g) j) := by
    refine ae_all_iff.2 fun n => ?_
    have hv1 := mP_valid (hv n).1
    have hv2 := mP_permits (hv n).2
    rw [eV] at hv1 hv2
    have hs : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ Syn k := fun w hw => ae_sync ⟨hk.1, hk.2.le⟩ hw
    have mf := N43_3Fin.meas_flip.aemeasurable (μ := b'.law)
    filter_upwards [ae_path hk hb' (hv n).1 (hv n).2, ae_of_ae_map mf (by rw [map_law hb']; exact ae_path hk (mst_valid hb') hv1 hv2),
      N59_1Fin.ae_launchE hk hb' (hv n).1 (hv n).2 (meas_syn k) hs, N65_4Fin.ae_launchAt (φ := -θ) hk hb' (hv n).1 (hv n).2 (meas_syn k) hs,
      ae_of_ae_map mf (by rw [map_law hb']; exact N65_4Fin.ae_launchAt (φ := θ) hk (mst_valid hb') hv1 hv2 hE hE')] with g g1 g2 g3 g4 g5
    exact ⟨g1, g2, g3, g4, g5⟩
  have hmt : AEMeasurable (targetField k m) (mst b).law := (N33_1FinBd.measurable_targetField hm.ne').aemeasurable
  have mf := N43_3Fin.meas_flip.aemeasurable (μ := b.law)
  filter_upwards [ae_arr (m := m) hk hb hU ha, ae_of_ae_map mf (by rw [map_law hb]; exact key),
    ae_of_ae_map mf (by rw [map_law hb]; exact ae_of_ae_map hmt (by rw [hlaw]; exact hall))] with h h1 h2 h3 c q hA
  obtain ⟨a1, a2⟩ := h1 c q hA
  obtain ⟨n, T, y, hi, hc⟩ := h2 c (-q) a1
  obtain ⟨g1, g2, g3, g4, g5⟩ := h3 n
  rw [flip_targ hm] at g2 g5
  have ht := twin_stages hk hb' g1 (by rw [eV, flip_targ hm]; exact g2) g3 n
  rw [eV, flip_targ hm] at ht
  refine ⟨mst b', up (mP (v n)) θ s, n, T, -y, ?_, g2, g5, ?_⟩
  · rw [ht.idx, ← eV, mP_get, hi]
    show some (mT (foreverTurn (-θ) s.opp)) = _
    simp only [mT, foreverTurn, neg_neg, opp2]
  rw [a2, part_mir'] at hc
  have ok := (g1.launch n _ hi hc.run).ok
  exact come_mir ht (g4 n) (fun t ht' => ok.reg.gen.2.1 t ht') (by rw [neg_neg]; exact hc)

end IGBlueprint.Lib.N72_8Fin.Bkt
