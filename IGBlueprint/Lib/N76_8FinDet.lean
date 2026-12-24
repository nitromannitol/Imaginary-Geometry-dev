import IGBlueprint.Lib.N76_8FinCnd
import IGBlueprint.Lib.N76_8FinRdo
import IGBlueprint.Lib.N46_3FinBdd
import IGBlueprint.Lib.N29_9FinSame
import IGBlueprint.Lib.N5_2FinN

/-!
# Node 76.8: the projected path determines its walls and its chord

A chord which visits all real points sweeps both walls. Two lifts of one projected path differ by one deck translation, so the walls agree up to this
translation (`same_walls`). If the walls and the lens are the same then the chords are the same (`one_inj`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped NNReal Real

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk lineArc mem_closure_upSet mem_closure_downSet const_of_exp_one)
open IGBlueprint.Lib.N48_4Fin (Str)
open IGBlueprint.Lib.N46_3Fin (Ful Aa Cs lpr)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam)
open IGBlueprint.Lib.N74_1Ray (sig sig_pos sig_lt_one)
open IGBlueprint.Lib.N74_3Fin (one one_eq one_contOn fr_half)
open IGBlueprint.Lib.N77_2Fin (ngl)

variable {a c a' c' : Passage} {l l' : Lens} {b b' A : Curve}

/-! ### Chords -/

/-- A chord which visits its ends once and visits all real points. -/
structure Cd (b : Curve) : Prop where
  sub : b.trace ⊆ closure half
  st : b.run 0 = pt 0
  fn : b.run 1 = pole
  mid : ∀ v ∈ Ioo (0:ℝ) 1, b.run v ≠ pt 0 ∧ b.run v ≠ pole
  real : ∀ x : ℝ, realPt x ∈ b.trace

theorem Cd.aa (h : Cd b) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : b.run t ∈ Aa :=
  ⟨h.sub ⟨t,Ioo_subset_Icc_self ht,rfl⟩,fun e => e.elim (h.mid t ht).1 (h.mid t ht).2⟩

theorem Cd.real_time (h : Cd b) {x : ℝ} (hx : x ≠ 0) : ∃ t ∈ Ioo (0:ℝ) 1, b.run t = realPt x := by
  obtain ⟨t,ht,e⟩ := h.real x
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,e⟩
  · rintro rfl
    rw [h.st] at e
    have := OnePoint.coe_injective e
    exact hx (by exact_mod_cast this.symm)
  · rintro rfl
    rw [h.fn] at e
    exact OnePoint.coe_ne_infty _ e.symm

theorem Gap.ful (G : Gap a c l) : Ful a c l := ⟨G.str,G.apart,G.conn,G.inc⟩

/-! ### The walls are swept -/

theorem gap_wall (G : Gap a c l) {z : ℂ} (hz : z ∈ range a.pos ∪ range c.pos) : z ∈ Cs a c ∧ z ∉ a.gapRegion c := by
  have na : ∀ {f : ℝ → ℂ}, ProperLine f → ∀ {w}, w ∈ range f → w ∉ upSet f ∧ w ∉ downSet f := fun {f} hf {w} hw =>
    ⟨(mem_closure_downSet hf).1 (hf.subset_closure_sides hw).2,(mem_closure_upSet hf).1 (hf.subset_closure_sides hw).1⟩
  rcases hz with hz | hz
  · obtain ⟨h1,h2⟩ := na G.str.la hz
    exact ⟨⟨h2,fun h => h1 (G.str.h1.2 h)⟩,fun h => h1 h.1⟩
  · obtain ⟨h1,h2⟩ := na G.str.lc hz
    exact ⟨⟨fun h => h2 (G.str.h1.1 h),h1⟩,fun h => h2 h.2⟩

/-- **Every point of a wall is visited by the lift.** -/
theorem swept (G : Gap a c l) (hb : Cd b) {z : ℂ} (hz : z ∈ range a.pos ∪ range c.pos) : ∃ t ∈ Ioo (0:ℝ) 1, lpr l (b.run t) = z := by
  obtain ⟨h1,h2⟩ := gap_wall G hz
  obtain ⟨x,hx,e⟩ := G.ful.lpr_surj h1
  rcases N5_2Fin.closure_half_cases' hx.1 with h | h | ⟨r,rfl⟩
  · exact absurd (e ▸ G.ful.lpr_open h) h2
  · exact absurd (Or.inr h) hx.2
  · have hr : r ≠ 0 := by
      rintro rfl
      exact hx.2 (Or.inl (by simp [realPt]))
    obtain ⟨t,ht,h⟩ := hb.real_time hr
    exact ⟨t,ht,by rw [h,e]⟩

/-! ### Lifts of the projected path -/

theorem line_deck {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, Complex.exp (f t) = Complex.exp (g t)) :
    ∃ n : ℤ, ∀ t, f t = deck n (g t) := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h 0)
  refine ⟨n,fun t => ?_⟩
  have h2 : f t-g t = f 0-g 0 := const_of_exp_one (S := univ) (d := fun s => f s-g s) isPreconnected_univ (hf.sub hg).continuousOn
    (fun s _ => by rw [Complex.exp_sub,h s,div_self (Complex.exp_ne_zero _)]) (mem_univ t) (mem_univ 0)
  have h3 : f t = g t+(f 0-g 0) := by rw [←h2]; ring
  rw [h3,hn]; unfold deck fullTurn; push_cast; ring

/-- The clock of the projected path. -/
structure Ck (A : Curve) (l : Lens) (b : Curve) (φ : ℝ → ℝ) : Prop extends Clk φ where
  mid : ∀ t ∈ Ioo (0:ℝ) 1, φ t ∈ Ioo (0:ℝ) 1
  run : ∀ t ∈ Ioo (0:ℝ) 1, A.run (φ t) = pt (Complex.exp (lpr l (b.run t)))

theorem exists_ck (G : Gap a c l) (hb : Cd b) : ∃ φ, Ck (one l b) l b φ := by
  have h0 := one_contOn G.str G.inc hb.sub
  obtain ⟨φ,h⟩ := exists_clocked h0
  obtain ⟨e0,e1⟩ := N46_3Fin.ends_full G.str G.apart G.inc
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hr : ∀ t ∈ Ioo (0:ℝ) 1, (one l b).run (φ t) = pt (Complex.exp (lpr l (b.run t))) := fun t ht => by
    rw [one_eq G.str G.inc hb.sub,h.run t (Ioo_subset_Icc_self ht),(G.ful.lpr_eq (hb.aa ht)).1]
    exact N34_5FinPrj.expPacked_pk _
  have r0 : (one l b).run 0 = pole := by
    have := h.run 0 m0
    rw [h.toClk.zero,←one_eq G.str G.inc hb.sub,hb.st,N17_2Ends.exchange_pt_zero,show l.chart pole = pt 1 from e1,N42_4Fin.expPacked_one] at this
    exact this
  have r1 : (one l b).run 1 = pt 0 := by
    have := h.run 1 m1
    have e2 : exchange pole = pt 0 := by rw [←N17_2Ends.exchange_pt_zero,N3_2.exchange_exchange]
    rw [h.toClk.one,←one_eq G.str G.inc hb.sub,hb.fn,e2,show l.chart (pt 0) = pt (-1) from e0,N42_4Fin.expPacked_neg] at this
    exact this
  refine ⟨φ,⟨h.toClk,fun t ht => ?_,hr⟩⟩
  have hm := h.maps (Ioo_subset_Icc_self ht)
  refine ⟨lt_of_le_of_ne hm.1 fun e => ?_,lt_of_le_of_ne hm.2 fun e => ?_⟩
  · have := hr t ht
    rw [←e,r0] at this
    exact OnePoint.coe_ne_infty _ this.symm
  · have := hr t ht
    rw [e,r1] at this
    exact Complex.exp_ne_zero _ (OnePoint.coe_injective this).symm

theorem Ck.surj_mid {φ : ℝ → ℝ} (h : Ck A l b φ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : ∃ t ∈ Ioo (0:ℝ) 1, φ t = u := by
  obtain ⟨t,ht,e⟩ := h.surj (Ioo_subset_Icc_self hu)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,e⟩
  · rintro rfl; rw [h.toClk.zero] at e; exact hu.1.ne e
  · rintro rfl; rw [h.toClk.one] at e; exact hu.2.ne e.symm

/-- **The lift** is one logarithm of the curve, up to a deck translation. -/
theorem Ck.lift {φ : ℝ → ℝ} (h : Ck A l b φ) (G : Gap a c l) (hb : Cd b) {L : ℝ → ℂ} (hL : Continuous L)
    (hE : ∀ r, Complex.exp (L r) = value (A.run (sig r))) : ∃ n : ℤ, ∀ t ∈ Ioo (0:ℝ) 1, lpr l (b.run t) = deck n (L (Real.log (φ t/(1-φ t)))) := by
  have hs : ∀ r : ℝ, sig r ∈ Ioo (0:ℝ) 1 := fun r => ⟨sig_pos r,sig_lt_one r⟩
  have c1 : Continuous fun r => lpr l (b.run (sig r)) :=
    G.ful.lpr_cont.comp_continuous ((N17_2Window.continuous_run b).comp sig_cont) fun r => hb.aa (hs r)
  have c2 : Continuous fun r => φ (sig r) := h.toClk.cont.comp_continuous sig_cont fun r => Ioo_subset_Icc_self (hs r)
  have c3 : Continuous fun r => L (Real.log (φ (sig r)/(1-φ (sig r)))) := by
    refine hL.comp (Continuous.log (c2.div (continuous_const.sub c2) fun r => ?_) fun r => ?_)
    · have := (h.mid _ (hs r)).2; linarith
    · have h1 := h.mid _ (hs r)
      exact (div_pos h1.1 (by linarith [h1.2])).ne'
  obtain ⟨n,hn⟩ := line_deck c1 c3 fun r => by
    rw [hE,sig_of (h.mid _ (hs r)),h.run _ (hs r)]; rfl
  refine ⟨n,fun t ht => ?_⟩
  have := hn (Real.log (t/(1-t)))
  rwa [sig_of ht] at this

theorem Ck.exists_log {φ : ℝ → ℝ} (h : Ck A l b φ) : ∃ L : ℝ → ℂ, Continuous L ∧ ∀ r, Complex.exp (L r) = value (A.run (sig r)) := by
  have h1 : ∀ r, ∃ z : ℂ, A.run (sig r) = pt (Complex.exp z) := fun r => by
    obtain ⟨t,ht,e⟩ := h.surj_mid ⟨sig_pos r,sig_lt_one r⟩
    exact ⟨_,by rw [←e]; exact h.run t ht⟩
  refine N23_1.exists_logLift (continuous_iff_continuousAt.2 fun r => ?_) fun r => ?_
  · obtain ⟨z,hz⟩ := h1 r
    exact ContinuousAt.comp (g := value) (f := fun r => A.run (sig r)) (WindSwap.continuousAt_value (by rw [hz]; exact OnePoint.coe_ne_infty _))
      ((N17_2Window.continuous_run A).comp sig_cont).continuousAt
  · obtain ⟨z,hz⟩ := h1 r
    rw [hz]; exact Complex.exp_ne_zero z

/-- **Two representations of one projected path.** -/
theorem two_lifts {φ φ' : ℝ → ℝ} (G : Gap a c l) (hb : Cd b) (h : Ck A l b φ) (G' : Gap a' c' l') (hb' : Cd b') (h' : Ck A l' b' φ') :
    ∃ m : ℤ, ∀ t ∈ Ioo (0:ℝ) 1, ∀ t' ∈ Ioo (0:ℝ) 1, φ t = φ' t' → lpr l (b.run t) = deck m (lpr l' (b'.run t')) := by
  obtain ⟨L,hL,hE⟩ := h.exists_log
  obtain ⟨n,hn⟩ := h.lift G hb hL hE
  obtain ⟨n',hn'⟩ := h'.lift G' hb' hL hE
  refine ⟨n-n',fun t ht t' ht' e => ?_⟩
  rw [hn t ht,hn' t' ht',e]
  unfold deck; push_cast; ring

end IGBlueprint.Lib.N76_8Fin
