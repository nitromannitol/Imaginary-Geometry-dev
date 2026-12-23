import IGBlueprint.Lib.N11_4AwcShr

/-!
# Node 11.4, `ChartStepC`: the two marks of a side

`IsFar`: the part of a shore over `offB J Z`. `Marks`: `b s` is the last point over the slit or the far levels, `m s` the last point over these
or over the far part of the own shore. `rest`: before `m s`, what is in the window and off the slit is over `offB J Z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off turn_ne line_turn turn_cl turn_win)
open IGBlueprint.Lib.N11_4Wlk.Rch (shore_wall shore_bar shore_closed ray_off end_win)

variable {J : Junction} {Z P S : Set Sph} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord} {k : Key} {U : Set Sph} {f : SphereMap}

/-- The far part of a shore. -/
structure IsFar (J : Junction) (Z : Set Sph) (k : Key) (t : Side) (G : Set Sph) : Prop where
  closed : IsClosed G
  conn : IsPreconnected G
  sub : G ⊆ shoreOf J k t
  off : G ⊆ offB J Z
  far : ∃ p ∈ G, p ∉ Win J
  near : ∀ p ∈ shoreOf J k t, p ∈ Win J → p ∉ G → p ∈ J.e.near (-(6 * J.L))
  arm : J.e.wallValue (J.p.wall t) ≠ 0 → ∃ (g : ℝ → Sph) (s τ : ℝ), Arm J Z k t g s τ ∧ G = g '' Icc s τ

theorem far_offB (hJ : Fit J) {p : Sph} (h : p ∉ Win J) : p ∈ offB J Z := Or.inr fun h' => h (near_win6 hJ h')

theorem end_offB (hP : SeatA J P Z) : J.e.turn (pt 0) ∉ offB J Z := fun h => h.elim (end_Z hP) fun h => h (point_near J _)

theorem isFar_arm (hJ : Fit J) (F : FlanksA J P Z x) (hS : SplitB J Z x) {t : Side}
    (ht : J.e.wallValue (J.p.wall t) ≠ 0) : ∃ G, IsFar J Z (x.key J .redraw) t G := by
  obtain ⟨g, s, τ, A⟩ := exists_arm hS ht
  have hsub : Icc s τ ⊆ Icc 0 τ := Icc_subset_Icc A.s0 le_rfl
  refine ⟨g '' Icc s τ, A.closed hsub, isPreconnected_Icc.image _ (A.cont.mono hsub), A.im ▸ image_mono hsub, ?_, ?_, ?_, fun _ => ⟨g, s, τ, A, rfl⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (A.late u hu).elim Or.inl fun h => Or.inr fun h' => h (near_sub _ (by linarith [hJ.pos]) h')
  · obtain ⟨u, hu, h⟩ := arm_far hJ F ht A
    exact ⟨g u, mem_image_of_mem g ⟨(not_lt.1 fun h' => h (near_win hJ (A.near u ⟨hu.1, h'.le⟩))), hu.2⟩, h⟩
  · intro p hp _ hn
    obtain ⟨u, hu, rfl⟩ := (A.im.symm ▸ hp : p ∈ g '' Icc 0 τ)
    exact near_sub _ (by linarith [hJ.pos]) (A.near u ⟨hu.1, not_lt.1 fun h' => hn (mem_image_of_mem g ⟨h'.le, hu.2⟩)⟩)

theorem isFar_wall (hJ : Fit J) (s : Side) (ht : J.e.wallValue (J.p.wall (arriveSide J.e s)) = 0) :
    ∃ G, IsFar J Z k (arriveSide J.e s) G := by
  have hs2 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  set φ : ℝ → Sph := fun c => J.e.turn (realPt (-(s.sign * c))) with hφ
  have hc : Continuous φ := (turnHomeo J.e).continuous.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop)))
  have habs : ∀ c : ℝ, 0 < c → |-(s.sign * c)| = c := fun c hc => by
    rw [abs_neg, abs_mul, abs_of_pos hc]; cases s <;> simp [Side.sign]
  refine ⟨closure (φ '' Ici (Real.exp (6 * J.L))), isClosed_closure, (isPreconnected_Ici.image _ hc.continuousOn).closure, ?_, ?_, ?_, ?_,
    fun h => absurd ht h⟩
  · rw [shore_wall ht]
    refine closure_mono ?_
    rintro _ ⟨c, hc, rfl⟩
    have hc0 : 0 < c := (Real.exp_pos _).trans_le hc
    exact N11_4Avc.phys J.e s (by rw [mul_neg, ← mul_assoc, hs2]; linarith)
  · refine (closure_minimal ?_ (isOpen_near J.e _).isClosed_compl).trans subset_union_right
    rintro _ ⟨c, hc, rfl⟩ h
    rw [N11_4Avc.turn_near, habs c ((Real.exp_pos _).trans_le hc)] at h
    exact not_le.2 h hc
  · refine ⟨φ (Real.exp (12 * J.L)), subset_closure (mem_image_of_mem _ (Real.exp_le_exp.2 (by linarith [hJ.pos]))), fun h => ?_⟩
    have h : J.e.turn (realPt _) ∈ J.e.near (-(12 * J.L)) := h
    rw [N11_4Avc.turn_near, habs _ (Real.exp_pos _)] at h
    exact lt_irrefl _ h
  · intro p hp hw hn
    rw [shore_wall ht] at hp
    obtain ⟨b, hb, rfl⟩ := ray_form s hp hw
    have hab : |b| = -(s.sign * b) := by
      have : |s.sign * b| = |b| := by rw [abs_mul]; cases s <;> simp [Side.sign]
      rw [← this, abs_of_nonpos hb]
    rw [N11_4Avc.turn_near]
    by_contra h
    refine hn (subset_closure ⟨|b|, not_lt.1 h, ?_⟩)
    show J.e.turn (realPt (-(s.sign * |b|))) = _
    rw [hab]
    congr 2
    have : s.sign * -(s.sign * b) = -b := by rw [mul_neg, ← mul_assoc, hs2, one_mul]
    rw [this, neg_neg]

theorem exists_far (hJ : Fit J) (F : FlanksA J P Z x) (hS : SplitB J Z x) (s : Side) :
    ∃ G, IsFar J Z (x.key J .redraw) (arriveSide J.e s) G := by
  by_cases ht : J.e.wallValue (J.p.wall (arriveSide J.e s)) = 0
  · exact isFar_wall hJ s ht
  · exact isFar_arm hJ F hS ht

/-- The last point of a side over a closed set which is off the end. -/
theorem exists_last (X : Ctx J S k U f) (s : Side) {C : Set Sph} (hC : IsClosed C) (h0 : k.2.start ∈ C) (he : J.e.turn (pt 0) ∉ C) :
    ∃ b ≥ 0, Vl f s b ∈ C ∧ ∀ y > b, Vl f s y ∉ C := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((X.vl_lim s).eventually (hC.isOpen_compl.mem_nhds he))
  set A : Set ℝ := Ici 0 ∩ Vl f s ⁻¹' C with hA
  have hAc : IsClosed A := isClosed_Ici.inter (hC.preimage (X.vl_cont s))
  have hAb : BddAbove A := ⟨Y, fun y hy => not_lt.1 fun h => hY y h.le hy.2⟩
  have hAn : A.Nonempty := ⟨0, mem_Ici.2 le_rfl, by show Vl f s 0 ∈ C; rwa [X.vl_zero]⟩
  have h := hAc.csSup_mem hAn hAb
  exact ⟨sSup A, h.1, h.2, fun y hy hyC => not_le.2 hy (le_csSup hAb ⟨mem_Ici.2 ((mem_Ici.1 h.1).trans hy.le), hyC⟩)⟩

/-- The two marks of each side. -/
structure Marks (J : Junction) (Z : Set Sph) (k : Key) (f : SphereMap) (G : Side → Set Sph) (b m : Side → ℝ) : Prop where
  isFar : ∀ s, IsFar J Z k (arriveSide J.e s) (G s)
  b0 : ∀ s, 0 ≤ b s
  bK : ∀ s, Vl f s (b s) ∈ Kt J k
  bO : ∀ s, ∀ y > b s, Vl f s y ∉ Kt J k
  m0 : ∀ s, 0 ≤ m s
  mK : ∀ s, Vl f s (m s) ∈ Kt J k ∪ G s
  mO : ∀ s, ∀ y > m s, Vl f s y ∉ Kt J k ∪ G s

theorem exists_marks (X : Ctx J S (x.key J .redraw) U f) (hP : SeatA J P Z) (F : FlanksA J P Z x) (hS : SplitB J Z x) :
    ∃ G b m, Marks J Z (x.key J .redraw) f G b m := by
  choose G hG using exists_far (P := P) (Z := Z) (x := x) X.ok F hS
  choose b b0 bK bO using fun s => exists_last X s (kt_closed J _) (start_kt J _) (end_kt X.slit)
  choose m m0 mK mO using fun s => exists_last X s ((kt_closed J _).union (hG s).closed) (Or.inl (start_kt J _))
    (fun h => h.elim (end_kt X.slit) fun h => end_offB hP ((hG s).off h))
  exact ⟨G, b, m, hG, b0, bK, bO, m0, mK, mO⟩

namespace Marks

variable {G : Side → Set Sph} {b m : Side → ℝ} (M : Marks J Z k f G b m)
include M

theorem le (s : Side) : b s ≤ m s := not_lt.1 fun h => M.mO s _ h (Or.inl (M.bK s))

end Marks

/-- **Before the second mark**, off the slit. -/
theorem rest (X : Ctx J S (x.key J .redraw) U f) (ok : ChdA J x r N₀ B₀) (hP : SeatA J P Z) (F : FlanksA J P Z x) (hR : RestA J x)
    (hS : SplitB J Z x) (hH : HullS J Z S) {G : Side → Set Sph} {b m : Side → ℝ} (M : Marks J Z (x.key J .redraw) f G b m) (s : Side)
    {y : ℝ} (hy : 0 < y) (hm : y ≤ m s) (hT : Vl f s y ∉ (x.key J .redraw).2.trace) : Vl f s y ∈ offB J Z := by
  have hJ := X.ok
  by_cases hw : Vl f s y ∈ Win J
  swap
  · exact far_offB hJ hw
  by_cases hG : Vl f s y ∈ G s
  · exact (M.isFar s).off hG
  have hyK : Vl f s y ∉ Kt J (x.key J .redraw) ∪ G s := by
    rintro ((h | h) | h)
    · exact hT h
    · exact h hw
    · exact hG h
  have hlt : y < m s := hm.lt_of_ne fun h => hyK (h ▸ M.mK s)
  rcases X.line_im hw hT with hn | ⟨t, ht, h⟩
  · exfalso
    obtain ⟨p, hp, hpw⟩ := (M.isFar s).far
    refine X.cross_low s hy hlt hn hw (N := Kt J (x.key J .redraw) ∪ G s)
      ((kt_conn hJ X.slit).union p (Or.inr hpw) hp (M.isFar s).conn) ((kt_U X.dom).union_left (shore_U X.dom (M.isFar s).sub)) ?_ ?_ hyK
      (M.mK s) (Or.inl (start_kt J _))
    · rintro p ((hp | hp) | hp) hpw
      · exact X.slitCl hp
      · exact absurd hpw hp
      · exact X.shore _ ((M.isFar s).sub hp)
    · exact fun h => h.elim (end_kt X.slit) fun h => end_offB hP ((M.isFar s).off h)
  · set σ := arriveSide J.e t with hσ
    have hσt : arriveSide J.e σ = t := arriveSide_arriveSide J.e t
    have hFar := M.isFar σ
    rw [hσt] at hFar
    obtain ⟨g, s', τ, A, hGe⟩ := hFar.arm ht
    obtain ⟨v, hv, e⟩ := (A.im.symm ▸ h : Vl f s y ∈ g '' Icc 0 τ)
    by_cases hvs : s' ≤ v
    · rw [← e]
      exact hFar.off (hGe ▸ mem_image_of_mem g ⟨hvs, hv.2⟩)
    exfalso
    have hv0 : 0 < v := hv.1.lt_of_ne fun h => X.ne_end _ (show Vl f s y = _ by rw [← e, ← h, A.zero])
    have hout : ∀ z > b σ, Vl f σ z ∈ shoreOf J (x.key J .redraw) t := by
      have := outer X ok hP F hR hS hH σ (M.b0 σ) (M.bO σ)
      rwa [hσt] at this
    have hall : ∀ z ≥ b σ, Vl f σ z ∈ shoreOf J (x.key J .redraw) t := fun z hz => by
      rcases (show b σ ≤ z from hz).eq_or_lt with h | h
      · rw [← h]
        refine (shore_closed J _ t).mem_of_tendsto ((X.vl_cont σ).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (b σ)))) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using hout z hz
      · exact hout z h
    have hmem := hall (m σ) (M.le σ)
    obtain ⟨w, hw', e'⟩ := (A.im.symm ▸ hmem : Vl f σ (m σ) ∈ g '' Icc 0 τ)
    have hsw : s' ≤ w := by
      by_contra hc
      have hnw : g w ∈ Win J := near_win hJ (A.near w ⟨hw'.1, (not_le.1 hc).le⟩)
      rcases M.mK σ with (h1 | h1) | h1
      · exact A.slit_off X.apart ht hw' hnw (e' ▸ h1)
      · exact h1 (e' ▸ hnw)
      · rw [hGe] at h1
        obtain ⟨w', h2, e2⟩ := h1
        have := A.inj ⟨A.s0.trans h2.1, h2.2⟩ hw' (e2.trans e'.symm)
        exact hc (this ▸ h2.1)
    obtain ⟨z, hz, ez⟩ := cover_arm X A σ (fun z hz => hall z ((M.le σ).trans hz)) hw' e'.symm hv0 ((not_le.1 hvs).trans_le hsw)
    have h1 := X.uniq (line_cl _) (line_cl (σ.sign * z)) hw hT (show Vl f σ z = Vl f s y by rw [ez, e])
    have h2 : σ.sign * z = s.sign * y := by exact_mod_cast OnePoint.coe_injective h1
    have hz0 : 0 < z := (M.m0 σ).trans_lt hz
    have h3 : σ = s := by
      rcases hσ' : σ <;> rcases hs' : s <;> simp only [hσ', hs', Side.sign] at h2 ⊢ <;> exfalso <;> linarith
    rw [h3] at h2 hz
    have h4 : z = y := mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h2
    linarith

end Lib.N11_4Awc
end IGBlueprint
