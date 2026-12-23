import IGBlueprint.Lib.N53_4FinVwC

/-!
# Node 53.4: step 3: the marks at a visit

`test_of`: for a bounded domain the mark `v` of the disk view, moved by the sheet of the section, passes the test of 45.1.
`viewStep`: step 3 of the node.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lg bd time_phys phys_time points_dom chart drives_pre Pre)
open IGBlueprint.Lib.N48_4Fin

variable {U : Window} {d : InwardLift} {o : OuterView} {t₀ : ℝ} {w : ℝ → ℝ}
variable {K : ℝ} {p : Seed} {h : WPField p.r} {m : ℤ} {c : ThinCut} {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {L : Lens} {G : HGraph}

/-- A chart of a bounded domain has no pole on the closed disk. -/
theorem fin_chart (hS : Chart U o.time o.f) (hb : Bornology.IsBounded (points U)) {z : ℂ} (hz : z ∈ closure D) : o.f (pt z) ≠ pole := by
  have h1 : o.f (pt z) ∈ closure ((fun z => o.f (pt z)) '' D) := ((hS.cont_pt z hz).mono subset_closure).mem_closure_image hz
  have h2 : IsCompact (pt '' closure (points U)) := hb.isCompact_closure.image OnePoint.continuous_coe
  have h3 : (fun z => o.f (pt z)) '' D ⊆ pt '' closure (points U) := by
    rintro _ ⟨y, hy, rfl⟩
    have h4 := N34_5Fin.chart_val hS.norm hy
    exact ⟨_, subset_closure h4.1, h4.2.symm⟩
  obtain ⟨y, -, hy⟩ := closure_minimal h3 h2.isClosed h1
  rw [← hy]; exact OnePoint.coe_ne_infty _

/-- Closed sets whose interiors are disjoint: the points of one interior which are in no other set are dense. -/
theorem dense_only {E J : ℤ → Set ℝ} (hE : ∀ j, IsClosed (E j)) (hJ : ∀ j, interior (E j) = J j) (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) (j : ℤ) :
    closure (J j) ⊆ closure {x ∈ closure (J j) | ∀ i, i ≠ j → x ∉ E i} := by
  have h1 : Dense (⋂ i, (frontier (E i))ᶜ) := dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl) fun i =>
    interior_eq_empty_iff_dense_compl.1 (interior_frontier (hE i))
  have h2 : J j ⊆ closure (J j ∩ ⋂ i, (frontier (E i))ᶜ) := by
    have ho : IsOpen (J j) := hJ j ▸ isOpen_interior
    exact h1.open_subset_closure_inter ho
  refine closure_minimal (h2.trans (closure_mono ?_)) isClosed_closure
  rintro x ⟨hx, hx'⟩
  refine ⟨subset_closure hx, fun i hi hxi => ?_⟩
  have h3 := mem_iInter.1 hx' i
  have h4 : x ∈ interior (E i) := by
    by_contra h5
    exact h3 ⟨subset_closure hxi, h5⟩
  exact disjoint_left.1 (hd i j hi) (hJ i ▸ h4) hx

/-- **The mark `v` passes the test.** -/
theorem test_of (hw : d.drives w) (ψ : ℝ ≃o ℝ) (hψ : ∀ t, d.L (ψ t) = S t) (hC : Cut K p h m c U T φ S L)
    (hS : Seen d o U (ψ (φ L c.stop))) (hdr : o.w = w o.time + m * fullTurn) (hb : Bornology.IsBounded (points U)) (hwv : o.w - o.v ∈ Icc 0 fullTurn)
    (hl : ∀ j : ℤ, interior {x | o.impression x ∈ packedDeck j '' c.raw.trace} = Ioo (o.vertex (j-1)) (o.vertex j)) :
    d.test o.time (w o.time) (o.v - m * fullTurn) := by
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have hfin : ∀ x, o.f (cpt x) ≠ pole := fun x => fin_chart hS.chart hb (RadSew.mem_closure_D_cis x)
  have himp : ∀ x, o.impression x = packed (d.impression o.time x) := fun x => by rw [hS.imp, ite_eq_right (hfin x)]
  have hcopy : ∀ j, d.prefixCopy o.time j = deck j '' (S '' Iic (φ L c.stop)) := fun j => by
    unfold InwardLift.prefixCopy
    rw [hS.phys, ← ψ.image_Iic, image_image d.L]
    congr 1; exact image_congr fun t _ => hψ t
  set E : ℤ → Set ℝ := fun j => {y | d.impression o.time y ∈ d.prefixCopy o.time j} with hE
  have hmem : ∀ j y, (o.impression (y + m * fullTurn) ∈ packedDeck j '' c.raw.trace) ↔ y ∈ E j := fun j y => by
    have h1 : d.impression o.time (y + m * fullTurn) = deck m (d.impression o.time y) := by
      rw [mul_comm]; exact N45_1Fin.impression_turn d _ _ _
    have hcomm : ∀ z, deck j (deck m z) = deck m (deck j z) := fun z => by simp only [deck]; ring
    show _ ↔ d.impression o.time y ∈ d.prefixCopy o.time j
    rw [himp, h1, hC.raw, hcopy]
    constructor
    · rintro ⟨x, rfl | ⟨_, ⟨z, hz, rfl⟩, rfl⟩, e⟩
      · have e1 : packedDeck j (pt 1) = pt 1 := by unfold packedDeck; rw [ite_eq_left]; exact .inr rfl
        rw [e1] at e; exact absurd e.symm (packed_ne _)
      · rw [pd_packed, hcomm] at e
        exact ⟨z, hz, N53_2Fin.deck_inj m (packed_inj e)⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨_, .inr ⟨_, ⟨z, hz, rfl⟩, rfl⟩, by rw [pd_packed, hcomm, e]⟩
  have hcont : Continuous (d.impression o.time) := by
    have : d.impression o.time = fun x : ℝ => N45_1Fin.lift (d.f o.time) o.time (x : ℂ) := funext fun x => N45_1Fin.impression_eq d _ x
    rw [this]
    refine (chart hw.1 o.time).lift_cont.comp_continuous Complex.continuous_ofReal fun x => ⟨by simp, ?_⟩
    rw [hS.same _ (N45_1Fin.exp_cl (by simp)), N45_1Fin.cis_eq]; exact hfin x
  have hEc : ∀ j, IsClosed (E j) := fun j => by
    refine IsClosed.preimage hcont ?_
    rw [hcopy]
    have h1 : deck j '' (S '' Iic (φ L c.stop)) = deck (-j) ⁻¹' (S '' Iic (φ L c.stop)) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have h2 := N53_2Fin.deck_neg' (-j) y
        rw [neg_neg] at h2
        show deck (-j) (deck j y) ∈ S '' Iic (φ L c.stop)
        rwa [h2]
      · intro hz; exact ⟨_, hz, N53_2Fin.deck_neg' j z⟩
    rw [h1]
    exact (Run'.lns hC.str.run _).closed.preimage (by unfold deck; fun_prop)
  set v := o.v - m * fullTurn with hv
  have hJ : ∀ j, interior (E j) = Ioo (v + fullTurn * j) (v + fullTurn * (j+1)) := fun j => by
    have h1 : E j = (Homeomorph.addRight (m * fullTurn : ℝ)) ⁻¹' {x | o.impression x ∈ packedDeck j '' c.raw.trace} := by
      ext y; exact (hmem j y).symm
    rw [h1, ← Homeomorph.preimage_interior, hl]
    ext y
    simp only [mem_preimage, Homeomorph.coe_addRight, mem_Ioo, OuterView.vertex, hv]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcl : ∀ j : ℤ, closure (Ioo (v + fullTurn * j) (v + fullTurn * (j+1))) = Icc (v + fullTurn * j) (v + fullTurn * (j+1)) := fun j =>
    closure_Ioo (by nlinarith)
  refine ⟨?_, fun j => ⟨fun x hx => ?_, ?_⟩⟩
  · rw [show w o.time - v = o.w - o.v by rw [hdr, hv]; ring]; exact hwv
  · have h1 : Icc (v + fullTurn * j) (v + fullTurn * (j+1)) ⊆ E j := by
      rw [← hcl, ← hJ]; exact closure_minimal interior_subset (hEc j)
    exact h1 hx
  · have h1 := dense_only hEc hJ (fun i j hij => ?_) j
    · rw [hcl] at h1; exact h1
    · rw [disjoint_left]
      rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
      rcases lt_or_gt_of_ne hij with h5 | h5
      · have h6 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h5
        nlinarith
      · have h6 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h5
        nlinarith

theorem cis_inj {x y : ℝ} (h : cis x = cis y) : ∃ n : ℤ, x = y + n * fullTurn := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 : ((x : ℂ) * Complex.I).im = ((y : ℂ) * Complex.I + n * (2 * π * Complex.I)).im := congrArg Complex.im hn
  simp at h1
  rw [h1]; unfold fullTurn; ring

/-- **Step 3.** -/
theorem viewStep : ViewStep := by
  intro K G p z h hK hp hz H hd w hw i hi o ho hlo
  obtain ⟨-, hat⟩ := H.cone
  obtain ⟨-, -, -, hv⟩ := hat ((lowVisits K G p z).pin h i)
  obtain ⟨hv, -, hdom, -⟩ := hv i hi
  set m := (lowVisits K G p z).pin h i with hm
  set c := cutAt K G p z i h with hc
  obtain ⟨T, φ, S, L, hC⟩ := cut_data hK hp H (m := m) (u := c.u) hv
  have hC : Cut K p h m c (N53_1Fin.dom G c) T φ S L := hC
  obtain ⟨ψ, hψ⟩ := hC.str.clk
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := ho
  have hdm : points (N53_1Fin.dom G c) = (strp K p h).dom (ψ (φ L c.stop)) := by
    rw [hC.dom]; exact (dom_shift (e := prj S) ψ hψ (fun _ => rfl) (fun _ => rfl) _).symm
  have hS := seen_of hd hw.1 hdm o3 o4
  have hch : c.chord = crd K p c.h c.l := by
    show graphPath K (criticalPair K) (c.l.signedGap p c.h) = _
    unfold Lens.signedGap crd; rw [hp.2.1]
  have hT : Tip c.K (c.l.signedGap c.p c.h) c.chord := by
    rw [hch]; exact (H.chd m c.l hv.1 hv.2.1).2
  have hdr := driver_eq hd hw ψ hψ hC hS hT o2 o7
  have hbd : Bornology.IsBounded (points (N53_1Fin.dom G c)) ↔ p.r < 2 * lam p.q := hv.2.2.2.2.2.2.2.2.2.2.2.1
  have hreg : points (N53_1Fin.dom G c) = (strp K p h).regionAt o.time := by
    rw [hdm]; unfold InwardLift.regionAt; rw [hS.phys]
  have htest : p.r < 2 * lam p.q → (strp K p h).test o.time (w o.time) (o.v - m * fullTurn) := fun hr => by
    unfold OuterView.locates at hlo
    rw [ite_eq_right (show ¬ 2 * lam c.p.q ≤ c.p.r from not_le.2 hr)] at hlo
    exact test_of hw ψ hψ hC hS hdr (hbd.2 hr) o6 hlo
  refine ⟨hS.region.trans hdom, hdr, htest, fun v hsv => ?_⟩
  rcases hsv.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hr : 2 * lam p.q ≤ p.r := not_lt.1 fun h3 => h1 o.time (hreg ▸ hbd.2 h3)
    unfold OuterView.locates at hlo
    rw [ite_eq_left (show 2 * lam c.p.q ≤ c.p.r from hr)] at hlo
    obtain ⟨h3, h4⟩ := h2 o.time
    have h5 : cpt (v o.time) ∈ accesses o.f pole := by
      have h6 : cpt (v o.time) ∈ accesses ((strp K p h).f o.time) pole := by rw [h3]; rfl
      exact ⟨h6.1, by rw [← h6.2]; exact (hS.same _ (RadSew.mem_closure_D_cis _)).symm⟩
    rw [hlo.1] at h5
    obtain ⟨n, hn⟩ := cis_inj (OnePoint.coe_injective (mem_singleton_iff.1 h5))
    have hft : 0 < fullTurn := by unfold fullTurn; positivity
    have h7 := hlo.2
    rw [hdr] at h7
    have h8 : ((m + n : ℤ) : ℝ) = 0 := by
      have e : ((m + n : ℤ) : ℝ) = m + n := by push_cast; ring
      have a1 : ((m + n : ℤ) : ℝ) < 1 := by rw [e]; by_contra hh; nlinarith [h7.1, h7.2, h4.1, h4.2, not_lt.1 hh]
      have a2 : (-1 : ℝ) < ((m + n : ℤ) : ℝ) := by rw [e]; by_contra hh; nlinarith [h7.1, h7.2, h4.1, h4.2, not_lt.1 hh]
      have a3 : m + n < 1 := by exact_mod_cast a1
      have a4 : -1 < m + n := by exact_mod_cast a2
      have : m + n = 0 := by omega
      rw [this]; simp
    push_cast at h8
    show o.v = v o.time + m * fullTurn
    rw [hn]
    have : (n : ℝ) = -m := by linarith
    rw [this]; ring
  · have hr : p.r < 2 * lam p.q := hbd.1 (hreg ▸ h1.1 _)
    have h3 := h2 _ _ (htest hr)
    show o.v = v o.time + m * fullTurn
    rw [h3]; ring

end IGBlueprint.Lib.N53_4Fin
