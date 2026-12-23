import IGBlueprint.Lib.N7_4FinBE
import IGBlueprint.Lib.N7_4FinT

/-!
# Node 7.4: the state of two lines after cuts

`At k s w σ α w' e' f C`: after the first line has run along `σ` and the second one along `α`, the chart of the
rest of the domain is `f`, the first line goes on from `0` with the word `w'` and the second one from `e'`; the
chart moves points by at most `C`. `At.triv`: the state at the start. `At.swap`: the two lines exchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_4Fin (Al img)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj aff_realPt)

/-- The state of two lines after cuts. -/
structure At (k : ℝ) (s : Side) (w : Word) (σ α : Curve) (w' : Word) (e' : ℝ) (f : SphereMap) (C : ℝ) :
    Prop where
  pre : N7_3Fin.Pre f
  off : ∀ p ∈ half, f p ∉ σ.trace ∧ f p ∉ α.trace
  edge : ∀ p ∈ closure half, p ∉ half → f p ∈ half → f p ∈ σ.trace ∨ f p ∈ α.trace
  seen : ∀ p ∈ closure half, ∀ p' ∈ closure half, f p = f p' → f p ∉ σ.trace → f p ∉ α.trace → p = p'
  near : ∀ z ∈ H, ‖localCoord f z - z‖ ≤ C
  far : ∃ X : ℝ, ∀ (τ : Side) (x : ℝ), X < τ.sign * x →
    ∃ u, f (realPt u) = realPt x ∧ realPt x ∉ σ.trace ∧ realPt x ∉ α.trace
  tipM : f (pt 0) = σ.finish ∧ (σ.finish ∈ half → ∀ p ∈ closure half, f p = σ.finish → p = pt 0)
  tipY : f (realPt e') = α.finish ∧ (α.finish ∈ half → ∀ p ∈ closure half, f p = α.finish → p = realPt e')
  pos : 0 ≤ s.sign * e'
  sep : σ.finish ∈ half ∨ α.finish ∈ half → 0 < s.sign * e'
  can : can k w' = w'
  fib : ∀ q : Sph, IsTotallyDisconnected (closure half ∩ f ⁻¹' {q})
  vis : ∀ y z : ℝ, f (realPt y) = realPt z → realPt z ∉ σ.trace → realPt z ∉ α.trace →
    (0 < s.sign * z → s.sign * e' < s.sign * y) ∧ (s.sign * z < 0 → s.sign * y < 0)
  onM : ∀ y : ℝ, f (realPt y) ∈ σ.trace → f (realPt y) ∉ α.trace → s.sign * y ≤ s.sign * e'
  onY : ∀ y : ℝ, f (realPt y) ∈ α.trace → f (realPt y) ∉ σ.trace → 0 ≤ s.sign * y
  hts : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
    (f (realPt y) ∉ σ.trace → f (realPt y) ∉ α.trace → ∀ z, f (realPt y) = realPt z →
      w'.heights k y = w.heights k z) ∧
    (f (realPt y) ∈ σ.trace → f (realPt y) ∉ α.trace →
      w'.heights k y = if s.sign * y < 0 then -(s.sign * lam k) else s.sign * lam k) ∧
    (f (realPt y) ∈ α.trace → f (realPt y) ∉ σ.trace →
      w'.heights k y = (if s.sign * y < s.sign * e' then -(s.sign * lam k) else s.sign * lam k) - hh k s)

variable {k : ℝ} {s : Side} {w : Word} {σ α : Curve} {w' : Word} {e' : ℝ} {f : SphereMap} {C : ℝ}

theorem coord_id (z : ℂ) : localCoord id z = z := rfl

/-- The state at the start. -/
theorem At.triv (hcan : N7_4Fin.can k w = w) :
    At k s w (Curve.const (pt 0)) (Curve.const (pt 0)) w 0 id 0 := by
  have hf : (Curve.const (pt 0)).finish = pt 0 := N42_1Fin.finish_const _
  have ht : ∀ {p}, p ∈ (Curve.const (pt 0)).trace ↔ p = pt 0 := fun {p} => by
    constructor
    · rintro ⟨u, hu, rfl⟩; exact N42_1Fin.const_run _ u hu
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, N42_1Fin.const_run _ 0 ⟨le_rfl, zero_le_one⟩⟩
  have h0 : pt 0 ∉ half := by rw [← realPt_zero]; exact N7_3Fin.realPt_not_half 0
  refine ⟨⟨continuousOn_id, injOn_id _, rfl, fun _ h => h, differentiableOn_id.congr fun z _ => coord_id z⟩,
    fun p hp => ?_, fun p _ hn hh => absurd hh hn, fun p _ p' _ h _ _ => h, fun z _ => ?_,
    ⟨0, fun τ x hx => ⟨x, rfl, ?_⟩⟩, ⟨hf.symm, fun h => absurd (hf ▸ h) h0⟩,
    ⟨by rw [hf]; exact realPt_zero, fun h => absurd (hf ▸ h) h0⟩, by rw [mul_zero], fun h => ?_, hcan,
    fun q => ?_, fun y z h _ _ => ?_, fun y h h1 => absurd h h1, fun y h h1 => absurd h h1,
    {0}, finite_singleton _, fun y hy => ?_⟩
  · have : p ∉ (Curve.const (pt 0)).trace := fun h => h0 (ht.1 h ▸ hp)
    exact ⟨this, this⟩
  · rw [coord_id, sub_self, norm_zero]
  · have : realPt x ∉ (Curve.const (pt 0)).trace := fun h => by
      rw [N42_1Fin.mem_const] at h
      rw [h, mul_zero] at hx
      exact lt_irrefl _ hx
    exact ⟨this, this⟩
  · rw [hf] at h
    exact absurd (h.elim id id) h0
  · exact fun K hK _ x hx y hy => (hK hx).2.trans (hK hy).2.symm
  · rw [mul_zero, realPt_inj h]; exact ⟨id, id⟩
  · have : realPt y ∉ (Curve.const (pt 0)).trace := fun h => hy (N42_1Fin.mem_const.1 h)
    exact ⟨fun _ _ z h => by rw [realPt_inj h], fun h => absurd h this, fun h => absurd h this⟩

/-- **The two lines exchanged.** -/
theorem At.swap (hk : 0 < k) (h : At k s w σ α w' e' f C) :
    At k s.opp (oword k s w 0) α σ (oword k s w' e') (-e') (f ∘ aff 1 e') (C + |e'|) := by
  have hE := N7_3Fin.Emb.aff one_pos e'
  have hun : ∀ p, aff 1 e' (aff 1 (-e') p) = p := fun p => aff_undo' e' p
  have hinv : ∀ {p q}, aff 1 e' p = q → p = aff 1 (-e') q := fun {p q} h1 => by rw [← h1, aff_undo2]
  have hm : MapsTo (aff 1 (-e')) half half := (N7_3Fin.Emb.aff one_pos (-e')).up
  have hhalf : ∀ {p}, aff 1 e' p ∈ half → p ∈ half := fun {p} h1 => by
    have := hm h1; rwa [aff_undo2] at this
  have hr : ∀ y, aff 1 e' (realPt y) = realPt (y + e') := fun y => by rw [aff_realPt, one_mul]
  have hso : ∀ x : ℝ, s.opp.sign * x = -(s.sign * x) := fun x => by rw [sign_opp, neg_mul]
  refine ⟨pre_comp h.pre hE, fun p hp => (h.off _ (hE.up hp)).symm, fun p hp hn hh => ?_,
    fun p hp p' hp' e h1 h2 => ?_, fun z hz => ?_, ?_, ⟨?_, fun h1 p hp e => ?_⟩, ⟨?_, fun h1 p hp e => ?_⟩,
    ?_, fun h1 => ?_, ?_, fun q => ?_, fun y z h1 h2 h3 => ?_, fun y h1 h2 => ?_, fun y h1 h2 => ?_, ?_⟩
  · exact (h.edge _ (hE.maps hp) (fun h1 => hn (hhalf h1)) hh).symm
  · exact hE.inj hp hp' (h.seen _ (hE.maps hp) _ (hE.maps hp') e h2 h1)
  · have hz' : z + e' ∈ H := by
      show 0 < (z + e').im
      simpa using (show 0 < z.im from hz)
    have e1 : localCoord (f ∘ aff 1 e') z = localCoord f (z + e') := by
      show value (f (pt (((1 : ℝ) : ℂ) * z + e'))) = value (f (pt (z + e')))
      rw [Complex.ofReal_one, one_mul]
    have e2 : localCoord f (z + e') - z = (localCoord f (z + e') - (z + e')) + e' := by ring
    rw [e1, e2]
    refine (norm_add_le _ _).trans (add_le_add (h.near _ hz') ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
  · obtain ⟨X, hX⟩ := h.far
    refine ⟨X, fun τ x hx => ?_⟩
    obtain ⟨u, h1, h2, h3⟩ := hX τ x hx
    exact ⟨u - e', by rw [Function.comp_apply, hr, sub_add_cancel]; exact h1, h3, h2⟩
  · rw [Function.comp_apply, ← realPt_zero, hr, zero_add]; exact h.tipY.1
  · have h2 := hinv (h.tipY.2 h1 _ (hE.maps hp) e)
    rw [h2, aff_realPt, one_mul, add_neg_cancel, realPt_zero]
  · rw [Function.comp_apply, hr, neg_add_cancel, realPt_zero]; exact h.tipM.1
  · have h2 := hinv (h.tipM.2 h1 _ (hE.maps hp) e)
    rw [h2, ← realPt_zero, aff_realPt, one_mul, zero_add]
  · rw [hso, mul_neg, neg_neg]; exact h.pos
  · rw [hso, mul_neg, neg_neg]; exact h.sep h1.symm
  · rw [oword_eq]; exact can_wdOf hk (stp_up w') e'
  · intro K hK hc
    have h1 : (aff 1 e' '' K).Subsingleton := h.fib q _ (by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨hE.maps (hK hp).1, (hK hp).2⟩) (hc.image _ (hE.cont.mono fun p hp => (hK hp).1))
    exact fun p hp p' hp' => hE.inj (hK hp).1 (hK hp').1 (h1 ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩)
  · rw [Function.comp_apply, hr] at h1
    obtain ⟨h4, h5⟩ := h.vis _ _ h1 h3 h2
    rw [hso, hso, hso]
    rw [mul_add] at h4 h5
    exact ⟨fun h6 => by linarith [h5 (by linarith)], fun h6 => by linarith [h4 (by linarith)]⟩
  · rw [Function.comp_apply, hr] at h1 h2
    have h3 := h.onY _ h1 h2
    rw [mul_add] at h3
    rw [hso, hso]; linarith
  · rw [Function.comp_apply, hr] at h1 h2
    have h3 := h.onM _ h1 h2
    rw [mul_add] at h3
    rw [hso]; linarith
  · obtain ⟨S, hS, h1⟩ := h.hts
    obtain ⟨S₁, hS₁, h2⟩ := oword_heights hk s w' e'
    obtain ⟨S₂, hS₂, h3⟩ := oword_heights hk s w 0
    have hop : hh k s.opp = -hh k s := by unfold hh; rw [sign_opp]; ring
    have hfs : ((fun y => y + e') ⁻¹' S).Finite := hS.preimage ((add_left_injective e').injOn)
    have hv : ∀ y z, f (realPt y) = realPt z → f (realPt y) ∉ σ.trace → f (realPt y) ∉ α.trace →
        z ∈ S₂ → y ∈ {y | ∃ z ∈ S₂, f (realPt y) = realPt z ∧ realPt z ∉ σ.trace ∧ realPt z ∉ α.trace} :=
      fun y z e h4 h5 h6 => ⟨z, h6, e, e ▸ h4, e ▸ h5⟩
    have hf2 : {y | ∃ z ∈ S₂, f (realPt y) = realPt z ∧ realPt z ∉ σ.trace ∧ realPt z ∉ α.trace}.Finite := by
      refine Set.Finite.of_finite_image (f := fun y => (value (f (realPt y))).re) (hS₂.subset ?_) ?_
      · rintro _ ⟨y, ⟨z, hz, e, -⟩, rfl⟩
        show (value (f (realPt y))).re ∈ S₂
        rw [e]; exact hz
      · rintro y ⟨z, -, e, h4, h5⟩ y' ⟨z', -, e', -, -⟩ h6
        have h7 : z = z' := by
          have h8 : (value (f (realPt y))).re = (value (f (realPt y'))).re := h6
          rw [e, e'] at h8; exact h8
        exact realPt_inj (h.seen _ (realPt_mem y) _ (realPt_mem y') (by rw [e, e', h7]) (e ▸ h4) (e ▸ h5))
    refine ⟨(fun y => y + e') ⁻¹' S ∪ S₁ ∪ {0} ∪ {-e'} ∪ (fun y => y + e') ⁻¹'
      {y | ∃ z ∈ S₂, f (realPt y) = realPt z ∧ realPt z ∉ σ.trace ∧ realPt z ∉ α.trace},
      (((hfs.union hS₁).union (finite_singleton _)).union (finite_singleton _)).union
        (hf2.preimage ((add_left_injective e').injOn)), fun y hy => ?_⟩
    simp only [mem_union, not_or, mem_singleton_iff] at hy
    obtain ⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, y5⟩ := hy
    obtain ⟨c1, c2, c3⟩ := h1 _ y1
    beta_reduce at c1 c2 c3
    rw [Function.comp_apply, hr, h2 y y2]
    beta_reduce
    refine ⟨fun h4 h5 z e => ?_, fun h4 h5 => ?_, fun h4 h5 => ?_⟩
    · have h6 : z ∉ S₂ := fun h6 => y5 (hv _ z e h5 h4 h6)
      rw [c1 h5 h4 z e, h3 z h6]
      beta_reduce
      rw [add_zero]
    · rw [c3 h4 h5, sub_add_cancel, hso y, sign_opp]
      have e1 : s.sign * (y + e') < s.sign * e' ↔ s.sign * y < 0 := by rw [mul_add]; constructor <;> intro h <;> linarith
      have e2 : -(s.sign * y) < 0 ↔ ¬ s.sign * y < 0 := by
        rw [neg_lt_zero, not_lt]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun e => y3 ((mul_eq_zero.1 e.symm).resolve_left (sign_ne s))⟩
      by_cases h6 : s.sign * y < 0
      · rw [ite_eq_left (e1.2 h6), ite_eq_right (fun h7 => (e2.1 h7) h6)]; ring
      · rw [ite_eq_right (fun h7 => h6 (e1.1 h7)), ite_eq_left (e2.2 h6)]; ring
    · rw [c2 h4 h5, hop, hso y, hso (-e'), sign_opp]
      have e1 : -(s.sign * y) < -(s.sign * -e') ↔ ¬ s.sign * (y + e') < 0 := by
        rw [mul_add, not_lt, mul_neg, neg_neg]
        refine ⟨fun h => by linarith, fun h => ?_⟩
        refine lt_of_le_of_ne (by linarith) fun e => y4 ?_
        have : s.sign * (y + e') = 0 := by rw [mul_add]; linarith
        linarith [(mul_eq_zero.1 this).resolve_left (sign_ne s)]
      by_cases h6 : s.sign * (y + e') < 0
      · rw [ite_eq_left h6, ite_eq_right (fun h7 => (e1.1 h7) h6)]; ring
      · rw [ite_eq_right h6, ite_eq_left (e1.2 h6)]; ring

end IGBlueprint.Lib.N7_4Fin
