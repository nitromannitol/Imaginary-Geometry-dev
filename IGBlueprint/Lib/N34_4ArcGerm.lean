import IGBlueprint.Lib.N34_4ObstTools
import IGBlueprint.Lib.N27_3TipFiber

/-! The sector of an arc in a half-disk at a contact with the line (node 34.4).

`β` runs in the closed half-disk from the line to the outer circle and its contacts with the
line come in order. At a contact time `t` there is one connected set, as near to `β t` as we
like and off the arc run up to `t`, whose closure contains the line just ahead of `β t` and the
arc at all times near `t`. The proof is Janiszewski's theorem, used twice, together with the
injectivity of the boundary extension for the arc. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

/-- An arc from the line to the unit circle in the closed half-disk, whose contacts with the
line come in the order given by the sign `σ`. -/
structure HalfArc (σ : ℝ) (β : ℝ → ℂ) (i F : ℝ) : Prop where
  cont : ContinuousOn β (Icc i F)
  inj : InjOn β (Icc i F)
  im : ∀ x ∈ Icc i F, 0 ≤ (β x).im
  start : (β i).im = 0
  small : ∀ x ∈ Ico i F, ‖β x‖ < 1
  fin : ‖β F‖ = 1
  order : ∀ p ∈ Icc i F, ∀ q ∈ Icc i F, p < q → (β p).im = 0 → (β q).im = 0 →
    σ * (β p).re < σ * (β q).re
  dense : ∀ p q, i ≤ p → p < q → q ≤ F → ∃ x ∈ Ioo p q, 0 < (β x).im

/-- The complementary component of the far point `3 i`. -/
def farC (A : Set ℂ) : Set ℂ := connectedComponentIn Aᶜ (3 * I)

theorem far_pt : (3 * I : ℂ) ∉ closedBall (0:ℂ) 2 := by
  rw [mem_closedBall, dist_zero_right, norm_mul, norm_I, mul_one]
  norm_num

theorem far_sub {A : Set ℂ} (hA : A ⊆ closedBall 0 2) : (closedBall (0:ℂ) 2)ᶜ ⊆ farC A :=
  (isPreconnected_compl_closedBall 0 (by norm_num)).subset_connectedComponentIn far_pt
    (compl_subset_compl.2 hA)

/-- A connected set off `A` which goes far lies in the far component. -/
theorem far_of_set {A S : Set ℂ} (hA : A ⊆ closedBall 0 2) (hS : IsPreconnected S)
    (hd : Disjoint S A) (hf : ∃ q ∈ S, q ∉ closedBall (0:ℂ) 2) : S ⊆ farC A := by
  obtain ⟨q, hq, hqf⟩ := hf
  have h1 : IsPreconnected ((closedBall (0:ℂ) 2)ᶜ ∪ S) :=
    (isPreconnected_compl_closedBall 0 (by norm_num)).union q hqf hq hS
  exact subset_union_right.trans (h1.subset_connectedComponentIn (Or.inl far_pt)
    (union_subset (compl_subset_compl.2 hA) fun z hz h2 => hd.le_bot ⟨hz, h2⟩))

theorem far_join {K1 K2 S1 S2 : Set ℂ} {p : ℂ} (h1 : IsCompact K1) (h2 : IsCompact K2)
    (h12 : IsPreconnected (K1 ∩ K2)) (b1 : K1 ⊆ closedBall 0 2) (b2 : K2 ⊆ closedBall 0 2)
    (s1 : IsPreconnected S1) (p1 : p ∈ S1) (d1 : Disjoint S1 K1)
    (f1 : ∃ q ∈ S1, q ∉ closedBall (0:ℂ) 2)
    (s2 : IsPreconnected S2) (p2 : p ∈ S2) (d2 : Disjoint S2 K2)
    (f2 : ∃ q ∈ S2, q ∉ closedBall (0:ℂ) 2) : p ∈ farC (K1 ∪ K2) := by
  refine QuantumZipper.CA.Topo.janiszewski h1 h2 h12 ?_ ?_ (far_of_set b1 s1 d1 f1 p1)
    (far_of_set b2 s2 d2 f2 p2)
  · rintro (h | h)
    exacts [far_pt (b1 h), far_pt (b2 h)]
  · rintro (h | h)
    exacts [d1.le_bot ⟨p1, h⟩, d2.le_bot ⟨p2, h⟩]

/-- A point of the closure of the far component off the obstacle lies in the component. -/
theorem far_closure {A : Set ℂ} (hA : IsClosed A) {q : ℂ} (hq : q ∈ closure (farC A))
    (hqA : q ∉ A) : q ∈ farC A := by
  have h2 : connectedComponentIn Aᶜ q ∈ 𝓝 q :=
    (hA.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hqA)
  obtain ⟨p, hp1, hp2⟩ := mem_closure_iff_nhds.1 hq _ h2
  have h3 : farC A = connectedComponentIn Aᶜ q := by
    unfold farC at hp2 ⊢
    rw [connectedComponentIn_eq hp1]; exact connectedComponentIn_eq hp2
  rw [h3]
  exact mem_connectedComponentIn hqA

theorem far_dom {K : Set ℂ} (hK : IsClosed K) (hb : K ⊆ closedBall 0 2) {q : ℂ} (hqH : q ∈ H)
    (hq : q ∈ farC (lineSeg 2 ∪ K)) : q ∈ H \ fillH K := by
  refine ⟨hqH, ob_notMem_fillH (by norm_num) hK hb hqH far_pt ?_⟩
  have h1 : farC (lineSeg 2 ∪ K) = connectedComponentIn (lineSeg 2 ∪ K)ᶜ q :=
    connectedComponentIn_eq hq
  rw [← h1]
  exact mem_connectedComponentIn fun h2 =>
    h2.elim (fun h => far_pt (lineSeg_sub 2 h)) fun h => far_pt (hb h)

section Arc
variable {β : ℝ → ℂ} {i F t : ℝ}

theorem arc_eq_re {x : ℝ} (h : (β x).im = 0) : β x = (((β x).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simp [h])

theorem arc_mono (h : HalfArc 1 β i F) {p q : ℝ} (hp : p ∈ Icc i F) (hq : q ∈ Icc i F)
    (hpq : p ≤ q) (h1 : (β p).im = 0) (h2 : (β q).im = 0) : (β p).re ≤ (β q).re := by
  rcases hpq.eq_or_lt with rfl | h3
  · exact le_rfl
  · have := h.order p hp q hq h3 h1 h2
    linarith

theorem arc_re_abs (h : HalfArc 1 β i F) {x : ℝ} (hx : x ∈ Icc i F) : |(β x).re| ≤ 1 := by
  refine (abs_re_le_norm _).trans ?_
  rcases hx.2.eq_or_lt with h1 | h1
  · rw [h1, h.fin]
  · exact (h.small x ⟨hx.1, h1⟩).le

theorem arc_ball (h : HalfArc 1 β i F) {p q : ℝ} (hp : i ≤ p) (hq : q ≤ F) :
    β '' Icc p q ⊆ closedBall 0 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  rcases (hx.2.trans hq).eq_or_lt with h1 | h1
  · rw [h1, h.fin]
  · exact (h.small x ⟨hp.trans hx.1, h1⟩).le

theorem arc_compact (h : HalfArc 1 β i F) {p q : ℝ} (hp : i ≤ p) (hq : q ≤ F) :
    IsCompact (β '' Icc p q) :=
  isCompact_Icc.image_of_continuousOn (h.cont.mono (Icc_subset_Icc hp hq))

theorem arc_conn (h : HalfArc 1 β i F) {p q : ℝ} (hp : i ≤ p) (hq : q ≤ F) :
    IsPreconnected (β '' Icc p q) :=
  isPreconnected_Icc.image _ (h.cont.mono (Icc_subset_Icc hp hq))

theorem arc_contacts (h : HalfArc 1 β i F) {p q : ℝ} (hp : i ≤ p) (hq : q ≤ F) :
    IsCompact {x | x ∈ Icc p q ∧ (β x).im = 0} := by
  have h1 : ContinuousOn (fun x => (β x).im) (Icc p q) :=
    continuous_im.comp_continuousOn (h.cont.mono (Icc_subset_Icc hp hq))
  have h2 : IsClosed (Icc p q ∩ (fun x => (β x).im) ⁻¹' {0}) :=
    h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact isCompact_Icc.of_isClosed_subset h2 inter_subset_left

/-- After the contact the arc is on the far side of the obstacle. -/
theorem arc_after (h : HalfArc 1 β i F) (hit : i ≤ t) (htF : t < F) (ht : (β t).im = 0) {x : ℝ}
    (hx : x ∈ Ioc t F) (hxi : 0 < (β x).im) : β x ∈ farC (lineSeg 2 ∪ β '' Icc i t) := by
  have hi : i ∈ Icc i F := ⟨le_rfl, hit.trans htF.le⟩
  have htm : t ∈ Icc i F := ⟨hit, htF.le⟩
  set J : Set ℂ := Complex.ofReal '' Icc (β i).re (β t).re with hJ
  have hJs : J ⊆ lineSeg 2 := by
    rintro _ ⟨r, hr, rfl⟩
    have h1 := abs_le.1 (arc_re_abs h hi)
    have h2 := abs_le.1 (arc_re_abs h htm)
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩
  have he : lineSeg 2 ∪ β '' Icc i t = lineSeg 2 ∪ (β '' Icc i t ∪ J) := by
    ext z; constructor
    · rintro (h1 | h1)
      exacts [Or.inl h1, Or.inr (Or.inl h1)]
    · rintro (h1 | h1 | h1)
      exacts [Or.inl h1, Or.inr h1, Or.inl (hJs h1)]
  have hint : lineSeg 2 ∩ (β '' Icc i t ∪ J) = J := by
    ext z; constructor
    · rintro ⟨⟨r, hr, rfl⟩, ⟨p, hp, hpe⟩ | h1⟩
      · have hp0 : (β p).im = 0 := by rw [hpe]; simp
        have hpm : p ∈ Icc i F := ⟨hp.1, hp.2.trans htF.le⟩
        have h1 := arc_mono h hi hpm hp.1 h.start hp0
        have h2 := arc_mono h hpm htm hp.2 hp0 ht
        rw [hpe] at h1 h2
        exact ⟨r, ⟨by simpa using h1, by simpa using h2⟩, rfl⟩
      · exact h1
    · exact fun h1 => ⟨hJs h1, Or.inr h1⟩
  rw [he]
  have hK2 : IsCompact (β '' Icc i t ∪ J) :=
    (arc_compact h le_rfl htF.le).union (isCompact_Icc.image continuous_ofReal)
  refine far_join (S1 := H) (S2 := β '' Icc x F ∪ (fun r : ℝ => (r:ℂ) * β F) '' Ici 1)
    (isCompact_lineSeg 2) hK2 ?_ (lineSeg_sub 2)
    (union_subset ((arc_ball h le_rfl htF.le).trans (closedBall_subset_closedBall (by norm_num)))
      (hJs.trans (lineSeg_sub 2)))
    (convex_halfSpace_im_gt 0).isPreconnected hxi ?_ ⟨3 * I, ?_, far_pt⟩ ?_
    (Or.inl ⟨x, ⟨le_rfl, hx.2⟩, rfl⟩) ?_ ?_
  · rw [hint]
    exact isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  · rw [Set.disjoint_left]
    rintro z hz ⟨r, hr, rfl⟩
    have : (0:ℝ) < (r:ℂ).im := hz
    simp at this
  · change (0:ℝ) < (3 * I : ℂ).im
    simp
  · refine (arc_conn h (hit.trans hx.1.le) le_rfl).union (β F) ⟨F, ⟨hx.2, le_rfl⟩, rfl⟩
      ⟨1, mem_Ici.2 le_rfl, by simp⟩ (isPreconnected_Ici.image _ (Continuous.continuousOn ?_))
    fun_prop
  · have hsm : ∀ z ∈ β '' Icc i t ∪ J, ‖z‖ < 1 := by
      rintro z (⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact h.small p ⟨hp.1, hp.2.trans_lt htF⟩
      · have h1 := h.small i ⟨le_rfl, hit.trans_lt htF⟩
        have h2 := h.small t ⟨hit, htF⟩
        rw [arc_eq_re h.start, norm_real, Real.norm_eq_abs] at h1
        rw [arc_eq_re ht, norm_real, Real.norm_eq_abs] at h2
        rw [norm_real, Real.norm_eq_abs]
        exact abs_lt.2 ⟨by linarith [(abs_lt.1 h1).1, hr.1], by linarith [(abs_lt.1 h2).2, hr.2]⟩
    rw [Set.disjoint_left]
    rintro z (⟨y, hy, rfl⟩ | ⟨r, hr, rfl⟩) hz
    · have hym : y ∈ Icc i F := ⟨hit.trans (hx.1.le.trans hy.1), hy.2⟩
      rcases hz with ⟨p, hp, hpe⟩ | ⟨r, hr, hre⟩
      · have := h.inj ⟨hp.1, hp.2.trans htF.le⟩ hym hpe
        linarith [hp.2, hx.1, hy.1]
      · have hy0 : (β y).im = 0 := by rw [← hre]; simp
        have h1 := h.order t htm y hym (hx.1.trans_le hy.1) ht hy0
        rw [← hre] at h1
        simp only [ofReal_re] at h1
        linarith [hr.2]
    · have h1 := hsm _ hz
      have hr1 : (1:ℝ) ≤ r := hr
      rw [norm_mul, h.fin, mul_one, norm_real, Real.norm_of_nonneg (by linarith)] at h1
      linarith
  · refine ⟨((3:ℝ):ℂ) * β F, Or.inr ⟨3, mem_Ici.2 (by norm_num), rfl⟩, ?_⟩
    rw [mem_closedBall, dist_zero_right, norm_mul, h.fin, mul_one, norm_real]
    norm_num

/-- Just before the contact the arc is visible from the far side. -/
theorem arc_before (h : HalfArc 1 β i F) (htF : t < F) (ht : (β t).im = 0) {y : ℝ}
    (hy : y ∈ Ioo i t) (hyi : 0 < (β y).im) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' ∈ Icc i t, |y' - y| ≤ ε ∧ β y' ∈ closure (farC (lineSeg 2 ∪ β '' Icc i t)) := by
  set η := min ε (min (y - i) (t - y)) with hη
  have hη0 : 0 < η := lt_min hε (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
  have hη1 : η ≤ y - i := (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : η ≤ t - y := (min_le_right _ _).trans (min_le_right _ _)
  have hyF : y ∈ Icc i F := ⟨hy.1.le, hy.2.le.trans htF.le⟩
  have hiF : i ∈ Icc i F := ⟨le_rfl, hyF.1.trans hyF.2⟩
  have htm : t ∈ Icc i F := ⟨hy.1.le.trans hy.2.le, htF.le⟩
  obtain ⟨pm, ⟨hpm, hpm0⟩, hpmax⟩ := (arc_contacts h le_rfl hyF.2).exists_isGreatest
    ⟨i, ⟨le_rfl, hy.1.le⟩, h.start⟩
  obtain ⟨pp, ⟨hpp, hpp0⟩, hpmin⟩ := (arc_contacts h (p := y) (q := t) hyF.1 htF.le).exists_isLeast
    ⟨t, ⟨hy.2.le, le_rfl⟩, ht⟩
  have hpmF : pm ∈ Icc i F := ⟨hpm.1, hpm.2.trans hyF.2⟩
  have hppF : pp ∈ Icc i F := ⟨hyF.1.trans hpp.1, hpp.2.trans htF.le⟩
  have hlt : pm < pp := by
    refine lt_of_le_of_ne (hpm.2.trans hpp.1) fun h1 => ?_
    have h2 : pm = y := le_antisymm hpm.2 (h1 ▸ hpp.1)
    rw [h2] at hpm0
    exact hyi.ne' hpm0
  have hre : (β pm).re < (β pp).re := by
    have := h.order pm hpmF pp hppF hlt hpm0 hpp0
    linarith
  have a1 := abs_le.1 (arc_re_abs h hpmF)
  have a2 := abs_le.1 (arc_re_abs h hppF)
  obtain ⟨X, hX1, hX2⟩ := exists_between hre
  -- contacts before and after `y`
  have cb : ∀ p ∈ Icc i y, (β p).im = 0 → (β p).re ≤ (β pm).re := fun p hp h0 =>
    arc_mono h ⟨hp.1, hp.2.trans hyF.2⟩ hpmF (hpmax ⟨hp, h0⟩) h0 hpm0
  have ca : ∀ p ∈ Icc y t, (β p).im = 0 → (β pp).re ≤ (β p).re := fun p hp h0 =>
    arc_mono h hppF ⟨hyF.1.trans hp.1, hp.2.trans htF.le⟩ (hpmin ⟨hp, h0⟩) hpp0 h0
  set K1 : Set ℂ := β '' Icc i (y - η) ∪ Complex.ofReal '' Icc (-2) X with hK1
  set K2 : Set ℂ := β '' Icc (y + η) t ∪ Complex.ofReal '' Icc X 2 with hK2
  have hm1 : ∀ p ∈ Icc i (y - η), p ∈ Icc i F := fun p hp => ⟨hp.1, by linarith [hp.2, hyF.2]⟩
  have hm2 : ∀ p ∈ Icc (y + η) t, p ∈ Icc i F := fun p hp =>
    ⟨by linarith [hp.1, hyF.1], hp.2.trans htF.le⟩
  have hint : K1 ∩ K2 = {(X:ℂ)} := by
    ext z; constructor
    · rintro ⟨⟨p, hp, hpe⟩ | ⟨r, hr, hre1⟩, ⟨q, hq, hqe⟩ | ⟨r', hr', hre2⟩⟩
      · have := h.inj (hm1 p hp) (hm2 q hq) (hpe.trans hqe.symm)
        linarith [hp.2, hq.1]
      · have h0 : (β p).im = 0 := by rw [hpe, ← hre2]; simp
        have h1 := cb p ⟨hp.1, by linarith [hp.2]⟩ h0
        rw [hpe, ← hre2, ofReal_re] at h1
        linarith [hr'.1]
      · have h0 : (β q).im = 0 := by rw [hqe, ← hre1]; simp
        have h1 := ca q ⟨by linarith [hq.1], hq.2⟩ h0
        rw [hqe, ← hre1, ofReal_re] at h1
        linarith [hr.2]
      · have h1 : r = r' := by exact_mod_cast hre1.trans hre2.symm
        have h2 : r = X := le_antisymm hr.2 (h1 ▸ hr'.1)
        rw [← hre1, h2]; exact mem_singleton _
    · rintro rfl
      exact ⟨Or.inr ⟨X, ⟨by linarith, le_rfl⟩, rfl⟩, Or.inr ⟨X, ⟨le_rfl, by linarith⟩, rfl⟩⟩
  have b1 : K1 ⊆ closedBall 0 2 := by
    refine union_subset ((arc_ball h le_rfl (by linarith [hyF.2])).trans
      (closedBall_subset_closedBall (by norm_num))) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact lineSeg_sub 2 ⟨r, ⟨hr.1, by linarith [hr.2]⟩, rfl⟩
  have b2 : K2 ⊆ closedBall 0 2 := by
    refine union_subset ((arc_ball h (by linarith [hyF.1]) htF.le).trans
      (closedBall_subset_closedBall (by norm_num))) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact lineSeg_sub 2 ⟨r, ⟨by linarith [hr.1], hr.2⟩, rfl⟩
  have hfar : β y ∈ farC (K1 ∪ K2) := by
    refine far_join (S1 := β '' Icc y t ∪ Complex.ofReal '' Ici (β pp).re)
      (S2 := β '' Icc i y ∪ Complex.ofReal '' Iic (β pm).re)
      ((arc_compact h le_rfl (by linarith [hyF.2])).union (isCompact_Icc.image continuous_ofReal))
      ((arc_compact h (by linarith [hyF.1]) htF.le).union (isCompact_Icc.image continuous_ofReal))
      (hint ▸ isPreconnected_singleton) b1 b2 ?_ (Or.inl ⟨y, ⟨le_rfl, hy.2.le⟩, rfl⟩) ?_ ?_
      ?_ (Or.inl ⟨y, ⟨hy.1.le, le_rfl⟩, rfl⟩) ?_ ?_
    · exact (arc_conn h hyF.1 htF.le).union (β pp) ⟨pp, hpp, rfl⟩
        ⟨(β pp).re, mem_Ici.2 le_rfl, (arc_eq_re hpp0).symm⟩
        (isPreconnected_Ici.image _ continuous_ofReal.continuousOn)
    · rw [Set.disjoint_left]
      rintro z (⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩) (⟨q, hq, hqe⟩ | ⟨r', hr', hre2⟩)
      · have := h.inj (hm1 q hq) ⟨hyF.1.trans hp.1, hp.2.trans htF.le⟩ hqe
        linarith [hq.2, hp.1]
      · have h0 : (β p).im = 0 := by rw [← hre2]; simp
        have h1 := ca p hp h0
        rw [← hre2, ofReal_re] at h1
        linarith [hr'.2]
      · have h0 : (β q).im = 0 := by rw [hqe]; simp
        have h1 := cb q ⟨hq.1, by linarith [hq.2]⟩ h0
        rw [hqe, ofReal_re] at h1
        linarith [mem_Ici.1 hr]
      · have h1 : r' = r := by exact_mod_cast hre2
        linarith [hr'.2, mem_Ici.1 hr]
    · refine ⟨((3:ℝ):ℂ), Or.inr ⟨3, mem_Ici.2 (by linarith), rfl⟩, ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_real]; norm_num
    · exact (arc_conn h le_rfl hyF.2).union (β pm) ⟨pm, hpm, rfl⟩
        ⟨(β pm).re, mem_Iic.2 le_rfl, (arc_eq_re hpm0).symm⟩
        (isPreconnected_Iic.image _ continuous_ofReal.continuousOn)
    · rw [Set.disjoint_left]
      rintro z (⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩) (⟨q, hq, hqe⟩ | ⟨r', hr', hre2⟩)
      · have := h.inj (hm2 q hq) ⟨hp.1, hp.2.trans hyF.2⟩ hqe
        linarith [hq.1, hp.2]
      · have h0 : (β p).im = 0 := by rw [← hre2]; simp
        have h1 := cb p hp h0
        rw [← hre2, ofReal_re] at h1
        linarith [hr'.1]
      · have h0 : (β q).im = 0 := by rw [hqe]; simp
        have h1 := ca q ⟨by linarith [hq.1], hq.2⟩ h0
        rw [hqe, ofReal_re] at h1
        linarith [mem_Iic.1 hr]
      · have h1 : r' = r := by exact_mod_cast hre2
        linarith [hr'.1, mem_Iic.1 hr]
    · refine ⟨((-3:ℝ):ℂ), Or.inr ⟨-3, mem_Iic.2 (by linarith), rfl⟩, ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_real]; norm_num
  by_contra hcon
  push Not at hcon
  have hAc : IsClosed (lineSeg 2 ∪ β '' Icc i t) :=
    ((isCompact_lineSeg 2).union (arc_compact h le_rfl htF.le)).isClosed
  have hsub : farC (K1 ∪ K2) ⊆ farC (lineSeg 2 ∪ β '' Icc i t) := by
    have hp : IsPreconnected (farC (K1 ∪ K2)) := isPreconnected_connectedComponentIn
    have ho : IsOpen (farC (lineSeg 2 ∪ β '' Icc i t)) := hAc.isOpen_compl.connectedComponentIn
    refine hp.subset_of_closure_inter_subset ho ⟨3 * I, ?_, ?_⟩ ?_
    · exact far_sub (union_subset b1 b2) far_pt
    · exact far_sub (union_subset (lineSeg_sub 2) ((arc_ball h le_rfl htF.le).trans
        (closedBall_subset_closedBall (by norm_num)))) far_pt
    · rintro q ⟨hq1, hq2⟩
      refine far_closure hAc hq1 ?_
      have hq3 := connectedComponentIn_subset _ _ hq2
      rintro (⟨r, hr, rfl⟩ | ⟨p, hp, rfl⟩)
      · rcases le_total r X with h1 | h1
        · exact hq3 (Or.inl (Or.inr ⟨r, ⟨hr.1, h1⟩, rfl⟩))
        · exact hq3 (Or.inr (Or.inr ⟨r, ⟨h1, hr.2⟩, rfl⟩))
      · rcases le_total p (y - η) with h1 | h1
        · exact hq3 (Or.inl (Or.inl ⟨p, ⟨hp.1, h1⟩, rfl⟩))
        · rcases le_total (y + η) p with h2 | h2
          · exact hq3 (Or.inr (Or.inl ⟨p, ⟨h2, hp.2⟩, rfl⟩))
          · exact hcon p hp ((abs_le.2 ⟨by linarith, by linarith⟩ : |p - y| ≤ η).trans
              (min_le_left _ _)) hq1
  exact connectedComponentIn_subset _ _ (hsub hfar) (Or.inr ⟨y, ⟨hy.1.le, hy.2.le⟩, rfl⟩)

/-- The whole arc is on the boundary of the exterior of the arc run up to the contact. -/
theorem arc_vis (h : HalfArc 1 β i F) (hit : i < t) (htF : t < F) (ht : (β t).im = 0) {y : ℝ}
    (hy : y ∈ Icc i F) : β y ∈ closure (H \ fillH (β '' Icc i t)) := by
  set K := β '' Icc i t with hK
  have hKc : IsClosed K := (arc_compact h le_rfl htF.le).isClosed
  have hKb : K ⊆ closedBall 0 2 :=
    (arc_ball h le_rfl htF.le).trans (closedBall_subset_closedBall (by norm_num))
  -- times off the line
  have key : ∀ x ∈ Ioo i F, 0 < (β x).im → β x ∈ closure (H \ fillH K) := by
    intro x hx hxi
    rcases lt_trichotomy x t with h1 | h1 | h1
    · rw [Metric.mem_closure_iff]
      intro ε hε
      set ε' := min (ε / 2) ((β x).im / 2) with hε'
      have hε0 : 0 < ε' := lt_min (half_pos hε) (half_pos hxi)
      obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (h.cont x ⟨hx.1.le, hx.2.le⟩) ε' hε0
      obtain ⟨y', hy', hyd, hyc⟩ := arc_before h htF ht ⟨hx.1, h1⟩ hxi (half_pos hδ)
      obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 hyc ε' hε0
      have h2 := hδb (x := y') ⟨hy'.1, hy'.2.trans htF.le⟩ (by rw [Real.dist_eq]; linarith)
      have h3 : dist (β x) w < ε' + ε' := by
        rw [dist_comm] at h2
        exact (dist_triangle _ _ _).trans_lt (add_lt_add h2 hwd)
      have h4 : ε' ≤ ε / 2 := min_le_left _ _
      have h5 : ε' ≤ (β x).im / 2 := min_le_right _ _
      refine ⟨w, far_dom hKc hKb ?_ hw, by linarith⟩
      have h6 := (abs_im_le_norm (β x - w)).trans_lt (dist_eq_norm (β x) w ▸ h3)
      rw [sub_im] at h6
      change 0 < w.im
      linarith [(abs_lt.1 h6).2]
    · rw [h1, ht] at hxi
      exact absurd hxi (lt_irrefl _)
    · exact subset_closure (far_dom hKc hKb hxi (arc_after h hit.le htF ht ⟨h1, hx.2.le⟩ hxi))
  -- the others by density
  rw [← isClosed_closure.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (h.cont y hy) ε hε
  have hiF : i < F := hit.trans htF
  obtain ⟨p, q, hp, hpq, hq, hd⟩ : ∃ p q, i ≤ p ∧ p < q ∧ q ≤ F ∧
      ∀ x ∈ Ioo p q, |x - y| < δ := by
    rcases hy.2.eq_or_lt with h1 | h1
    · refine ⟨max i (y - δ / 2), y, le_max_left _ _, max_lt (h1 ▸ hiF) (by linarith), hy.2, ?_⟩
      intro x hx
      have := (le_max_right i (y - δ/2)).trans_lt hx.1
      exact abs_lt.2 ⟨by linarith, by linarith [hx.2]⟩
    · refine ⟨y, min F (y + δ / 2), hy.1, lt_min h1 (by linarith), min_le_left _ _, ?_⟩
      intro x hx
      have := hx.2.trans_le (min_le_right F (y + δ/2))
      exact abs_lt.2 ⟨by linarith [hx.1], by linarith⟩
  obtain ⟨x, hx, hxi⟩ := h.dense p q hp hpq hq
  have hxm : x ∈ Ioo i F := ⟨hp.trans_lt hx.1, hx.2.trans_le hq⟩
  refine ⟨β x, key x hxm hxi, ?_⟩
  rw [dist_comm]
  exact hδb ⟨hxm.1.le, hxm.2.le⟩ (by rw [Real.dist_eq]; exact hd x hx)

/-- The line ahead of the contact is on the boundary of the exterior of the arc. -/
theorem arc_ahead (h : HalfArc 1 β i F) (hit : i ≤ t) (htF : t < F) (ht : (β t).im = 0) {x : ℝ}
    (hx : (β t).re < x) (hx3 : x ≤ 3) : (x : ℂ) ∈ closure (H \ fillH (β '' Icc i t)) := by
  set K := β '' Icc i t with hK
  have hKc : IsClosed K := (arc_compact h le_rfl htF.le).isClosed
  have hKb : K ⊆ closedBall 0 2 :=
    (arc_ball h le_rfl htF.le).trans (closedBall_subset_closedBall (by norm_num))
  have hd : Disjoint (Complex.ofReal '' Icc x 3) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ ⟨p, hp, hpe⟩
    have h0 : (β p).im = 0 := by rw [hpe]; simp
    have h1 := arc_mono h ⟨hp.1, hp.2.trans htF.le⟩ ⟨hit, htF.le⟩ hp.2 h0 ht
    rw [hpe, ofReal_re] at h1
    linarith [hr.1]
  obtain ⟨δ, hδ, hδd⟩ := hd.exists_thickenings (isCompact_Icc.image continuous_ofReal) hKc
  have h1 : Tendsto (fun s : ℝ => (x:ℂ) + (s : ℂ) * I) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have hcont : Continuous fun s : ℝ => (x:ℂ) + (s : ℂ) * I := by fun_prop
    have := hcont.tendsto 0
    simp only [ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  have him : ∀ r : ℝ, ((r:ℂ) + (s:ℂ) * I) ∈ H := fun r => by
    change 0 < ((r:ℂ) + (s:ℂ) * I).im
    simpa using hs.1
  refine far_dom hKc hKb (him x) ?_
  have hS : IsPreconnected ((fun r : ℝ => (r:ℂ) + (s:ℂ) * I) '' Icc x 3) :=
    isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))
  refine far_of_set (union_subset (lineSeg_sub 2) hKb) hS ?_ ⟨_, ⟨3, ⟨hx3, le_rfl⟩, rfl⟩, ?_⟩
    ⟨x, ⟨le_rfl, hx3⟩, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ (⟨r', hr', h2⟩ | h2)
    · have h3 := him r
      have h4 := congrArg Complex.im h2
      simp only [ofReal_im] at h4
      exact (ne_of_gt (show (0:ℝ) < _ from h3)) h4.symm
    · refine hδd.le_bot ⟨mem_thickening_iff.2 ⟨(r:ℂ), ⟨r, hr, rfl⟩, ?_⟩,
        self_subset_thickening hδ _ h2⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg hs.1.le]
      exact hs.2
  · rw [mem_closedBall, dist_zero_right, not_le]
    have h2 := abs_re_le_norm (((3:ℝ):ℂ) + (s:ℂ) * I)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at h2
    rw [abs_of_pos (by norm_num)] at h2
    linarith

theorem arc_obstacle (h : HalfArc 1 β i F) (hit : i ≤ t) (htF : t < F) :
    Obstacle44 (β '' Icc i t) := by
  have hcomp := arc_compact h (le_refl i) htF.le
  have hconn := arc_conn h (le_refl i) htF.le
  have hi : β i ∈ β '' Icc i t := ⟨i, ⟨le_rfl, hit⟩, rfl⟩
  refine ⟨hcomp.isBounded, ob_preconnected fun q hq =>
    ⟨_, Subset.rfl, hconn, hq, β i, hi, h.start⟩, β '' Icc i t, hcomp, ⟨⟨_, hi⟩, hconn⟩, ?_, ?_,
    ⟨β i, hi, h.start⟩, rfl⟩
  · exact IGBlueprint.Lib.N27_3.locConn_image_Icc (h.cont.mono (Icc_subset_Icc le_rfl htF.le))
  · rintro _ ⟨x, hx, rfl⟩
    exact h.im x ⟨hx.1, hx.2.trans htF.le⟩

theorem arc_injOn (h : HalfArc 1 β i F) (hit : i ≤ t) (htF : t < F) (ht : (β t).im = 0)
    {g : ℂ → ℂ} (hg : Ext44 (β '' Icc i t) g) : InjOn g Hbar := by
  refine ob_injOn hg (arc_compact h le_rfl htF.le).isClosed ?_ fun p hp => ob_robust hp ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact h.im x ⟨hx.1, hx.2.trans htF.le⟩
  · rintro _ ⟨l, hl, rfl⟩ hne
    by_cases h1 : p ∈ β '' Icc i l
    · refine ⟨β '' Icc l t, image_mono (Icc_subset_Icc hl.1 le_rfl), arc_conn h hl.1 htF.le,
        ⟨l, ⟨le_rfl, hl.2⟩, rfl⟩, ?_, β t, ⟨t, ⟨hl.2, le_rfl⟩, rfl⟩, ht⟩
      rintro ⟨q, hq, hqe⟩
      obtain ⟨q', hq', hqe'⟩ := h1
      have h2 := h.inj ⟨hq'.1, by linarith [hq'.2, hl.2]⟩ ⟨hl.1.trans hq.1, by linarith [hq.2]⟩
        (hqe'.trans hqe.symm)
      have h3 : q = l := le_antisymm (h2 ▸ hq'.2) hq.1
      exact hne (h3 ▸ hqe)
    · exact ⟨β '' Icc i l, image_mono (Icc_subset_Icc le_rfl hl.2),
        arc_conn h le_rfl (hl.2.trans htF.le), ⟨l, ⟨hl.1, le_rfl⟩, rfl⟩, h1, β i,
        ⟨i, ⟨le_rfl, hl.1⟩, rfl⟩, h.start⟩

/-- **The sector at a contact**, contacts from left to right. -/
theorem arc_germ_pos (h : HalfArc 1 β i F) (hit : i ≤ t) (htF : t < F) (ht : (β t).im = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ H ∩ ball (β t) ε ∧
      Disjoint S (β '' Icc i t) ∧ ∃ δ > (0:ℝ),
      (∀ x : ℝ, (β t).re ≤ x → x < (β t).re + δ → (x:ℂ) ∈ closure S) ∧
      (∀ x ∈ Icc i F, |x - t| < δ → β x ∈ closure S) ∧
      (t = i → ∀ x : ℝ, |x - (β t).re| < δ → (x:ℂ) ∈ closure S) := by
  have hte := arc_eq_re ht
  have hdist : ∀ x : ℝ, dist (x:ℂ) (β t) = |x - (β t).re| := fun x => by
    conv_lhs => rw [hte]
    rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  rcases hit.eq_or_lt with rfl | hit'
  · obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (h.cont i ⟨le_rfl, htF.le⟩) ε hε
    have hl : ∀ x : ℝ, |x - (β i).re| < ε → (x:ℂ) ∈ closure (H ∩ ball (β i) ε) := fun x hx =>
      ob_closure_ball (ob_ofReal_mem x) (by rw [hdist]; exact hx)
    refine ⟨H ∩ ball (β i) ε, ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected,
      Subset.rfl, ?_, min δ ε, lt_min hδ hε, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro z hz ⟨x, hx, rfl⟩
      have h1 : x = i := le_antisymm hx.2 hx.1
      have h2 : (0:ℝ) < (β x).im := hz.1
      rw [h1, ht] at h2
      exact lt_irrefl _ h2
    · intro x h1 h2
      exact hl x (abs_lt.2 ⟨by linarith, by linarith [min_le_right δ ε]⟩)
    · intro x hx h1
      refine ob_closure_ball (h.im x hx) (hδb hx ?_)
      rw [Real.dist_eq]
      exact h1.trans_le (min_le_left _ _)
    · exact fun _ x h1 => hl x (h1.trans_le (min_le_right _ _))
  · obtain ⟨g, hg⟩ := ob_ext (arc_obstacle h hit htF)
    have hgi := arc_injOn h hit htF ht hg
    have htm : t ∈ Icc i F := ⟨hit, htF.le⟩
    have hp := arc_vis h hit' htF ht htm
    obtain ⟨S, hSc, hSs, κ, hκ, hκb⟩ := ob_germ hg hgi hp hε
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (h.cont t htm) κ hκ
    refine ⟨S, hSc, fun z hz => ⟨(hSs hz).1.1, (hSs hz).2⟩, ?_, min δ (min κ 1),
      lt_min hδ (lt_min hκ one_pos), ?_, ?_, fun h1 => absurd h1 hit'.ne'⟩
    · rw [Set.disjoint_left]
      intro z hz hzK
      exact (hSs hz).1.2 ⟨(hSs hz).1.1, Or.inl (subset_closure hzK)⟩
    · intro x h1 h2
      have h3 := min_le_right δ (min κ 1)
      have h4 := min_le_left κ 1
      have h5 := min_le_right κ 1
      rcases h1.eq_or_lt with h6 | h6
      · rw [← h6, ← hte]
        exact hκb _ hp (by rw [dist_self]; exact hκ)
      · refine hκb _ (arc_ahead h hit htF ht h6 ?_) ?_
        · have := (abs_le.1 (arc_re_abs h htm)).2
          linarith
        · rw [hdist]
          exact abs_lt.2 ⟨by linarith, by linarith⟩
    · intro x hx h1
      exact hκb _ (arc_vis h hit' htF ht hx) (hδb hx (by
        rw [Real.dist_eq]; exact h1.trans_le (min_le_left _ _)))

end Arc

/-- The mirror `z ↦ -conj z`. -/
def mir (z : ℂ) : ℂ := -(starRingEnd ℂ) z

theorem mir_mir (z : ℂ) : mir (mir z) = z := by simp [mir]
theorem mir_re (z : ℂ) : (mir z).re = -z.re := by simp [mir]
theorem mir_im (z : ℂ) : (mir z).im = z.im := by simp [mir]
theorem mir_norm (z : ℂ) : ‖mir z‖ = ‖z‖ := by simp [mir]
theorem mir_ofReal (x : ℝ) : mir (x:ℂ) = ((-x : ℝ):ℂ) := by simp [mir]
theorem continuous_mir : Continuous mir := continuous_conj.neg
theorem mir_dist (z w : ℂ) : dist (mir z) (mir w) = dist z w := by
  have : mir z - mir w = mir (z - w) := by simp [mir]; ring
  rw [dist_eq_norm, dist_eq_norm, this, mir_norm]

theorem mir_closure {S : Set ℂ} {z : ℂ} (h : mir z ∈ closure S) : z ∈ closure (mir '' S) := by
  have h1 := image_closure_subset_closure_image continuous_mir ⟨_, h, rfl⟩
  rwa [mir_mir] at h1

/-- **The sector at a contact**, with either order of the contacts. -/
theorem arc_germ {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {β : ℝ → ℂ} {i F t : ℝ} (h : HalfArc σ β i F)
    (hit : i ≤ t) (htF : t < F) (ht : (β t).im = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ H ∩ ball (β t) ε ∧
      Disjoint S (β '' Icc i t) ∧ ∃ δ > (0:ℝ),
      (∀ x : ℝ, 0 ≤ σ * (x - (β t).re) → |x - (β t).re| < δ → (x:ℂ) ∈ closure S) ∧
      (∀ x ∈ Icc i F, |x - t| < δ → β x ∈ closure S) ∧
      (t = i → ∀ x : ℝ, |x - (β t).re| < δ → (x:ℂ) ∈ closure S) := by
  rcases hσ with rfl | rfl
  · obtain ⟨S, h1, h2, h3, δ, hδ, h4, h5, h6⟩ := arc_germ_pos h hit htF ht hε
    exact ⟨S, h1, h2, h3, δ, hδ, fun x hx hd => h4 x (by linarith) (by linarith [(abs_lt.1 hd).2]),
      h5, h6⟩
  · have h' : HalfArc 1 (fun x => mir (β x)) i F :=
      { cont := continuous_mir.comp_continuousOn h.cont
        inj := fun x hx y hy he => h.inj hx hy (by
          have := congrArg mir he
          simpa only [mir_mir] using this)
        im := fun x hx => by rw [mir_im]; exact h.im x hx
        start := by rw [mir_im]; exact h.start
        small := fun x hx => by rw [mir_norm]; exact h.small x hx
        fin := by rw [mir_norm]; exact h.fin
        order := fun p hp q hq hpq h1 h2 => by
          rw [mir_im] at h1 h2
          have := h.order p hp q hq hpq h1 h2
          rw [mir_re, mir_re]
          linarith
        dense := fun p q hp hpq hq => by
          obtain ⟨x, hx, hxi⟩ := h.dense p q hp hpq hq
          exact ⟨x, hx, by rw [mir_im]; exact hxi⟩ }
    obtain ⟨S, h1, h2, h3, δ, hδ, h4, h5, h6⟩ :=
      arc_germ_pos h' hit htF (by rw [mir_im]; exact ht) hε
    rw [mir_re] at h4 h6
    refine ⟨mir '' S, h1.image _ continuous_mir.continuousOn, ?_, ?_, δ, hδ, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨show 0 < (mir z).im by rw [mir_im]; exact (h2 hz).1, ?_⟩
      have := (h2 hz).2
      rw [mem_ball] at this ⊢
      rw [← mir_dist, mir_mir]
      exact this
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hxe⟩
      refine h3.le_bot ⟨hz, x, hx, ?_⟩
      change mir (β x) = z
      rw [hxe, mir_mir]
    · intro x hx hd
      refine mir_closure ?_
      rw [mir_ofReal]
      exact h4 _ (by linarith) (by linarith [(abs_lt.1 hd).1])
    · intro x hx hd
      exact mir_closure (h5 x hx hd)
    · intro hte x hd
      refine mir_closure ?_
      rw [mir_ofReal]
      refine h6 hte _ ?_
      rw [show -x - -(β t).re = -(x - (β t).re) by ring, abs_neg]
      exact hd

end IGBlueprint.Lib.N34_4
