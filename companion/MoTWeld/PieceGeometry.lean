import MoTWeld.Defs
import MoTWeld.PieceLog
import MoT.S16C3BF

/-!
# A component of the slit plane is a bead with the geometry of 76.3

`pieceGeometry`: the bead which belongs to a component of the complement of the curve has a strip chart and two banks as Section 76 demands, and it
pulls back the field of the cone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.PieceChart

open MoT.Anc

variable {γ : ℝ} {q : Dec ⊤ 1} {d : CutData}

/-- No pinch time of the shore `s` is inside the bank `s` of a bead. -/
theorem pinch_off {c : Curve} (hg : Sk16.SlitGeometry c d) {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome)
    (hab : ∀ s, (d.piece m').a s < (d.piece m').b s) (s : Side) :
    (d.piece m').a s ∉ Ioo ((d.piece m).a s) ((d.piece m).b s) ∧ (d.piece m').b s ∉ Ioo ((d.piece m).a s) ((d.piece m).b s) := by
  have h1 := hab s
  rcases lt_trichotomy (lab d.out m) (lab d.out m') with h | h | h
  · have h2 := hg.apart m m' hm hm' h s
    exact ⟨fun h3 => absurd h3.2 (not_lt.2 h2), fun h3 => absurd h3.2 (not_lt.2 (h2.trans h1.le))⟩
  · obtain rfl := hg.labels m m' hm hm' h
    exact ⟨fun h3 => lt_irrefl _ h3.1, fun h3 => lt_irrefl _ h3.2⟩
  · have h2 := hg.apart m' m hm' hm h s
    exact ⟨fun h3 => absurd h3.1 (not_lt.2 (h1.le.trans h2)), fun h3 => absurd h3.1 (not_lt.2 h2)⟩

theorem bead_of (hd : IsSlitCut γ q d) (hg : Sk16.SlitGeometry (q.2 0) d) {m : ℕ} (hm : (d.out m).isSome)
    (he : ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) :
    ∃ L, Bead (q.2 0) L (d.piece m).F (d.piece m).U (d.piece m).a (d.piece m).b (d.piece m).u := by
  obtain ⟨L, hL⟩ := hg.lift
  have hp := fun {m} (hm : (d.out m).isSome) => (Sk16.piece_of hd hm).1
  have hab : ∀ s, (d.piece m).a s < (d.piece m).b s := fun s => ((hp hm).2 s).2.2.1
  have a1 : ∀ s, (d.piece m).a s ∈ Ioo (0 : ℝ) 1 := fun s => ⟨(he s).1, (hab s).trans (he s).2⟩
  have b1 : ∀ s, (d.piece m).b s ∈ Ioo (0 : ℝ) 1 := fun s => ⟨(he s).1.trans (hab s), (he s).2⟩
  have hc := hg.contacts L hL
  have pin : ∀ x ∈ pinchPairs d, x.1 ∈ Ioo (0 : ℝ) 1 → x.2 ∈ Ioo (0 : ℝ) 1 → L x.2 = L x.1 + 2 * π * Complex.I := fun x hx h1 h2 =>
    (hc.symm ▸ (⟨⟨h1, h2⟩, subset_closure hx⟩ : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∩ closure (pinchPairs d)) : x ∈ liftContacts L).2.2
  have wl : ∀ t, beadWall L .left t = L t + 2 * π * Complex.I := fun t => by simp [beadWall, fullTurn]
  have wr : ∀ t, beadWall L .right t = L t := fun t => by simp [beadWall]
  have away : ∀ x ∈ liftContacts L, x.1 ∉ Ioo ((d.piece m).a .left) ((d.piece m).b .left) ∧
      x.2 ∉ Ioo ((d.piece m).a .right) ((d.piece m).b .right) := by
    have h1 : closure (pinchPairs d) ⊆ {x | x.1 ∈ (Ioo ((d.piece m).a .left) ((d.piece m).b .left))ᶜ} ∩
        {x | x.2 ∈ (Ioo ((d.piece m).a .right) ((d.piece m).b .right))ᶜ} := by
      refine closure_minimal ?_ ((isOpen_Ioo.isClosed_compl.preimage continuous_fst).inter (isOpen_Ioo.isClosed_compl.preimage continuous_snd))
      rintro x ⟨m', hm', h⟩
      have k := pinch_off hg hm hm' fun s => ((hp hm').2 s).2.2.1
      rcases h with rfl | rfl
      · exact ⟨(k .left).1, (k .right).1⟩
      · exact ⟨(k .left).2, (k .right).2⟩
    intro x hx
    rw [hc] at hx
    exact h1 hx.2
  refine ⟨L, hL, hg.simple L hL, Sk16.piece_ext hd hm, ?_, ⟨0, unitInterval.zero_mem, ((hg.ends 0 unitInterval.zero_mem).1).2 rfl⟩,
    Sk16.pole_mem_trace hg, fun s => ((hp hm).2 s).1.2.1, fun s => ((hp hm).2 s).1.2.2, fun s => ⟨(he s).1, hab s, (he s).2⟩,
    fun s => ((hp hm).2 s).2.2.2.2.1, fun s => ((hp hm).2 s).2.2.2.2.2.1, fun s => ((hp hm).2 s).2.2.2.2.2.2.1,
    fun s => ((hp hm).2 s).2.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · exact disjoint_left.2 fun z hz => Lib.SphereTopology.isComp_subset (Sk16.piece_comp hd hg hm) hz
  · rintro (_ | _)
    · rw [wl]; exact (pin _ ⟨m, hm, .inl rfl⟩ (a1 _) (a1 _)).symm
    · exact wr _
  · rintro (_ | _)
    · rw [wl]; exact (pin _ ⟨m, hm, .inr rfl⟩ (b1 _) (b1 _)).symm
    · exact wr _
  · rintro (_ | _)
    · refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
      have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨(he .left).1.trans ht.1, ht.2.trans (he .left).2⟩
      rw [wl, show Side.left.opp = .right from rfl, wr] at e
      exact (away (t, t') ⟨ht1, ht', e⟩).1 ht
    · refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
      have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨(he .right).1.trans ht.1, ht.2.trans (he .right).2⟩
      rw [wr, show Side.right.opp = .left from rfl, wl] at e
      exact (away (t', t) ⟨ht', ht1, e.symm⟩).2 ht

theorem closed_strip {z : ℂ} (hz : z ∈ closure stripArea) : 0 ≤ z.im ∧ z.im ≤ π :=
  closure_minimal (t := {w : ℂ | 0 ≤ w.im} ∩ {w : ℂ | w.im ≤ π}) (fun _ h => ⟨h.1.le, h.2.le⟩)
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)) hz

theorem closed_half {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h1 : z ∈ closure IGBlueprint.H := by
    rw [show IGBlueprint.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; exact hz
  exact map_mem_closure OnePoint.continuous_coe h1 fun w (hw : w ∈ IGBlueprint.H) => (⟨w, hw, rfl⟩ : pt w ∈ half)

/-- The geometry. -/
theorem geometry (hd : IsSlitCut γ q d) (hg : Sk16.SlitGeometry (q.2 0) d) (h0 : (q.2 0).start = pt 0) (h1 : (q.2 0).finish = pole)
    {m : ℕ} (hm : (d.out m).isSome) (he : ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) (τ : ℝ) :
    (slitBead γ (d.piece m) q.1 τ).geometry (q.2 0) := by
  obtain ⟨L, hB⟩ := bead_of hd hg hm he
  obtain ⟨l, l1, l3, l0, lp, lb⟩ := hB.exists_log
  obtain ⟨-, hS, hbij⟩ := hB.strip_core l1 l3 l0 lp lb
  have hr : 0 < Real.exp τ := Real.exp_pos τ
  have hproj : beadProjection (q.2 0) = fun w => pt (Complex.exp w) := funext fun w => beadProjection_zero h0 w
  refine ⟨.inl ⟨h0, h1⟩, L, (d.piece m).a, (d.piece m).b, l '' half, (fun p => pt (l p)) ∘ dilation (Real.exp τ), hB.lift.1, hB.simple,
    fun t ht => by rw [hproj]; exact (hB.lift.2 t ht).symm, hB.times, ?_⟩
  have wr : ∀ t, beadWall L .right t = L t := fun t => by simp [beadWall]
  refine ⟨(wr _).trans (hB.enter .left).symm, (wr _).trans (hB.leave .left).symm, hB.disj, ?_, ?_, Sk16.piece_comp hd hg hm, fun z hz => ?_, fun s => ?_⟩
  · rw [wr, wr]
    exact N47_2FinLaw.strip_dil hS hr
  · rw [hproj]; exact hbij
  · have k1 : pt (Complex.exp (z + τ)) ∈ closure half := by
      refine closed_half ?_
      rw [Complex.exp_im]
      have := closed_strip hz
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by simpa using this.1) (by simpa using this.2))
    have k2 : dilation (Real.exp τ) (pt (Complex.exp z)) = pt (Complex.exp (z + τ)) := by
      rw [N6_5.dilation_pt, Complex.ofReal_exp, ← Complex.exp_add, add_comm]
    rw [hproj]
    show (d.piece m).F (pt (Complex.exp (z + τ))) = pt (Complex.exp (l (dilation (Real.exp τ) (pt (Complex.exp z)))))
    rw [k2]; exact l3 _ k1
  · have hmaps : ∀ x : ℝ, Real.exp (τ + x) ∈ Ioi (0 : ℝ) := fun x => Real.exp_pos _
    refine ⟨fun x => (d.piece m).u s (Real.exp (τ + x)), ?_, fun x y hxy => ?_, ?_, fun y => ?_, fun x => ?_⟩
    · exact (hB.cont s).comp_continuous (Real.continuous_exp.comp (continuous_const.add continuous_id)) hmaps
    · exact hB.mono s (hmaps x) (hmaps y) (Real.exp_lt_exp.2 (by linarith))
    · rw [← hB.onto s]
      ext t
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, hmaps x, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Real.log y - τ, by simp only [add_sub_cancel]; rw [Real.exp_log hy]⟩
    · cases s <;> simp [slitBead, Side.sign]
    · have k2 : dilation (Real.exp τ) (pt (Complex.exp ((x : ℂ) + ((if s = .left then π else 0 : ℝ) : ℂ) * Complex.I))) =
          realPt (s.sign * Real.exp (τ + x)) := by
        rw [N6_5.dilation_pt]
        refine congrArg pt ?_
        cases s
        · simp [Side.sign, Complex.exp_add]
        · simp [Side.sign, Complex.exp_add]
      show pt (l (dilation (Real.exp τ) _)) = _
      rw [k2, lb s _ (hmaps x)]

/-- **The bead of a component has the geometry of Section 76** and pulls back the field. -/
theorem pieceGeometry :
    ∀ (γ : ℝ) (q : Dec ⊤ 1) (d : CutData) (τ : ℝ), IsSlitCut γ q d → Sk16.SlitGeometry (q.2 0) d →
    (q.2 0).start = pt 0 → (q.2 0).finish = pole → ∀ m, (d.out m).isSome → (∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) →
      (slitBead γ (d.piece m) q.1 τ).pullsField γ (q.2 0) q.1 := by
  intro γ q d τ hd hg h0 h1 m hm he
  refine ⟨geometry hd hg h0 h1 hm he τ, ?_⟩
  have hpU : pole ∉ (d.piece m).U := fun h => Lib.SphereTopology.isComp_subset (Sk16.piece_comp hd hg hm) h (Sk16.pole_mem_trace hg)
  obtain ⟨-, d1, b1⟩ := S13C0.chart_fin ((Sk16.piece_of hd hm).1.2 .left).1 hpU
  have hf : Conf (localCoord (d.piece m).F) hWin ⊤ := ⟨d1, b1.injOn, fun _ _ => trivial⟩
  have ht : Conf (fun z : ℂ => z + τ) quantumStrip quantumStrip :=
    { diff := by fun_prop
      inj := fun z _ w _ h => by simpa using h
      maps := fun z hz => by rw [mem_strip] at hz ⊢; simpa using hz }
  have hc := hf.comp (conf_exp.comp ht)
  have e1 : (slitBead γ (d.piece m) q.1 τ).field = chg γ quantumStrip (localCoord (slitBead γ (d.piece m) q.1 τ).strip) q.1 := by
    show chg γ quantumStrip (fun z : ℂ => z + τ) (chg γ quantumStrip Complex.exp (chg γ hWin (localCoord (d.piece m).F) q.1)) = _
    rw [chg_comp γ conf_exp ht, chg_comp γ hf (conf_exp.comp ht)]
    rfl
  have hc' : Conf (localCoord (slitBead γ (d.piece m) q.1 τ).strip) quantumStrip ⊤ := hc
  rw [e1]
  obtain ⟨P, p1, p2, -, p4⟩ := Lib.N4_6FieldCompose.pullAdd_rule hc'.diff hc'.inj hc'.maps (hc'.corr_cont γ)
  intro φ
  refine ⟨P φ, p1 φ, p4 φ, ?_⟩
  unfold chg
  rw [p2]
  simp only [corr, quantumQ_eq]

end MoT.Weld.PieceChart
