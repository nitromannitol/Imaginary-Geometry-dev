import IGBlueprint.Lib.N79_1DmfGap

/-!
# Node 79.1, line 2 of a grown cut: a disk of `J` is read on a component of the cut strip of `I`

`region_read`: the reading of the region of a disk of `J` is a component of the strip of `I` minus the two joined pieces, it lies in the gap of `I`, and its closure is the
reading of the closed disk.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmf

open IGBlueprint N79_1Rul N79_1Dlv Set Filter Topology
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RingEdge (τ)
open scoped Real Classical

variable {I J : AnnularCut} {A B C : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

theorem comp_of {A U : Set Sph} (hU : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty) (hA : U ⊆ A) (hcl : closure U ∩ A ⊆ U) : IsComp A U := by
  obtain ⟨z, hz⟩ := hn
  refine ⟨z, hA hz, Subset.antisymm (hc.subset_connectedComponentIn hz hA) ?_⟩
  have h1 : connectedComponentIn A z ⊆ U ∪ (closure U)ᶜ := fun x hx => by
    by_cases h : x ∈ closure U
    · exact Or.inl (hcl ⟨h, connectedComponentIn_subset _ _ hx⟩)
    · exact Or.inr h
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
    (disjoint_left.2 fun x hx h => h (subset_closure hx)) h1 ⟨z, mem_connectedComponentIn (hA hz), hz⟩

theorem comp_closed {A U : Set Sph} (h : IsComp A U) : closure U ∩ A ⊆ U := by
  obtain ⟨z, hz, rfl⟩ := h
  rintro x ⟨hx, hxA⟩
  have h1 : IsPreconnected (insert x (connectedComponentIn A z)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  exact h1.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hz)) (insert_subset hxA (connectedComponentIn_subset _ _)) (Or.inl rfl)

theorem deck_back (z : ℂ) : deck 1 (deck (-1) z) = z := by simp [deck]

theorem mem_shift {z : ℂ} : pt z ∈ (AnnularCut.liftShift B 1).trace ↔ pt (deck (-1) z) ∈ B.trace := by
  rw [shift_trace]
  constructor
  · rintro ⟨x, hx, e⟩
    induction x using OnePoint.rec with
    | infty => exact absurd e (OnePoint.infty_ne_coe z)
    | coe w =>
      have h1 : deck 1 w = z := OnePoint.coe_injective e
      rw [← h1]
      have : deck (-1) (deck 1 w) = w := by simp [deck]
      rw [this]; exact hx
  · intro h
    exact ⟨_, h, congrArg pt (deck_back z)⟩

/-- **The joined pieces in the open strip**: line 1 and its next translate. -/
theorem strip_pieces {I : AnnularCut} (st : B.start = pt ((I.driver : ℂ) * Complex.I)) {z : ℂ} (hz : z ∈ I.openStrip) :
    pt z ∈ (I.pieces B true).1.trace ∪ (I.pieces B true).2.trace ↔ pt z ∈ B.trace ∨ pt (deck (-1) z) ∈ B.trace := by
  have j1 := (line_spec I.force I.driver).2.1.trans st.symm
  have st2 : (AnnularCut.liftShift B 1).start = pt (((I.driver + fullTurn : ℝ) : ℂ) * Complex.I) := by
    refine (N53_2Fin.start_map_on (cont_deck 1).continuousOn).trans ?_
    rw [st]
    show pt (deck 1 _) = _
    congr 1; unfold deck; push_cast; ring
  have j2 := (line_spec I.force (I.driver + fullTurn)).2.1.trans st2.symm
  have off : ∀ x y : ℝ, pt z ∉ ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace := fun x y h => by
    obtain ⟨t, e⟩ := (line_spec x y).2.2 h
    have h1 : (t : ℂ) * Complex.I = z := OnePoint.coe_injective e
    have h2 : 0 < z.re := hz.1
    rw [← h1] at h2; simp at h2
  show pt z ∈ (Curve.join _ _).trace ∪ (Curve.join _ _).trace ↔ _
  rw [N7_3Fin.trace_join j1, N7_3Fin.trace_join j2, ← mem_shift]
  constructor
  · rintro ((h | h) | (h | h))
    · exact absurd h (off _ _)
    · exact Or.inl h
    · exact absurd h (off _ _)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

theorem on_line {I : AnnularCut} (h0 : (value B.start).re = 0) (h1 : (value B.finish).re = I.modulus) (hf : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (value (B.run t)))
    {z : ℂ} (hz : z ∈ I.openStrip) : pt z ∈ B.trace ↔ z ∈ range (I.extendedLine B).pos := by
  constructor
  · rintro ⟨t, ht, e⟩
    refine ⟨t, ?_⟩
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + ((t - 1 : ℝ) : ℂ)) = _
    rw [ite_eq_right (not_lt.2 ht.1), ite_eq_left ht.2, e]; rfl
  · rintro ⟨t, e⟩
    obtain ⟨u, hu, e1⟩ := ext_strip h0 h1 (t := t) (by rw [e]; exact hz)
    exact ⟨u, hu, by rw [hf u hu, ← e1, e]⟩

theorem _root_.IGBlueprint.Lib.N79_1Dlv.Rest.startJ (R : Rest I J A B C T Φ Φc) : C.start = pt ((J.driver : ℂ) * Complex.I) := by
  obtain ⟨G, hG⟩ := R.ordJ
  exact (hG.1 false).2.1

theorem _root_.IGBlueprint.Lib.N79_1Dlv.Rest.startI (R : Rest I J A B C T Φ Φc) : B.start = pt ((I.driver : ℂ) * Complex.I) := by
  obtain ⟨G, hG⟩ := R.ordI
  exact (hG.1 false).2.1

theorem _root_.IGBlueprint.Lib.N79_1Dlv.Rest.endsI (R : Rest I J A B C T Φ Φc) : (value B.start).re = 0 ∧ (value B.finish).re = I.modulus := by
  obtain ⟨G, hG⟩ := R.ordI
  obtain ⟨z, hz, h3⟩ := (hG.1 false).2.2.1
  have h3' : pt z = B.finish := h3
  refine ⟨?_, by rw [← h3']; exact hz⟩
  rw [R.startI]
  show ((I.driver : ℂ) * Complex.I).re = 0
  simp

/-- One turn on the closed strip. -/
theorem turn_closed (R : Rest I J A B C T Φ Φc) {w : ℂ} (hw : w ∈ Root79Tail.closedStrip J.modulus) : Φc (deck 1 w) = deck 1 (Φc w) := by
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  have dc : Continuous (deck 1) := by unfold deck; fun_prop
  have dm : MapsTo (deck 1) (Root79Tail.closedStrip J.modulus) (Root79Tail.closedStrip J.modulus) := fun z hz => by
    show (deck 1 z).re ∈ Icc (0 : ℝ) J.modulus
    rw [show (deck 1 z).re = z.re by simp [deck]]; exact hz
  have h1 : EqOn (fun z => Φc (deck 1 z)) (fun z => deck 1 (Φc z)) J.openStrip := fun z hz => by
    show Φc (deck 1 z) = deck 1 (Φc z)
    rw [R.closes.eq (deck_strip 1 hz), turn R hz, R.closes.eq hz]
  refine h1.of_subset_closure (R.closes.cont.comp dc.continuousOn dm) (dc.comp_continuousOn R.closes.cont) (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_ hw
  show _ ⊆ closure (Complex.re ⁻¹' Ioo 0 J.modulus)
  rw [Complex.closure_preimage_re, closure_Ioo mJ.ne]
  exact Subset.rfl

/-- A point of the inner edge of `J` which is read in the open strip of `I` is read on a translate of line 1. -/
theorem inner_read (R : Rest I J A B C T Φ Φc) {y : ℝ} (h : 0 < (Φc (y * Complex.I)).re) :
    ∃ n : ℤ, Φc (y * Complex.I) ∈ range (deck n ∘ (I.extendedLine B).pos) := by
  have hT := R.grown.time
  obtain ⟨t, ht, htA⟩ := R.pre
  have key : ∀ m : ℤ, (∃ v ∈ Icc (0 : ℝ) T, Φc (y * Complex.I) = value (A.run v) + m * τ) → ∃ n : ℤ, Φc (y * Complex.I) ∈ range (deck n ∘ (I.extendedLine B).pos) := by
    rintro m ⟨v, hv, e⟩
    have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hT.2.le⟩
    have tv : t * v ∈ Icc (0 : ℝ) 1 := unitInterval.mul_mem ht hv1
    refine ⟨m, t * v, ?_⟩
    show deck m (if t * v < 0 then value B.start + ((t * v : ℝ) : ℂ) else if t * v ≤ 1 then value (B.run (t * v)) else value B.finish + ((t * v - 1 : ℝ) : ℂ)) = _
    rw [ite_eq_right (not_lt.2 tv.1), ite_eq_left tv.2, deck_add, e, ← htA, N48_3Fin.part_run B ht hv1]
  have f0 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  set k : ℤ := ⌊(y - J.driver) / fullTurn⌋ with hk
  have k1 : (k : ℝ) * fullTurn ≤ y - J.driver := (le_div_iff₀ f0).1 (Int.floor_le _)
  have k2 : y - J.driver < (k + 1) * fullTurn := (div_lt_iff₀ f0).1 (Int.lt_floor_add_one _)
  obtain ⟨h1, h2⟩ := N79_1Dlm.arms R.grown R.closes k
  rcases le_total y (J.force + fullTurn * k) with h3 | h3
  · rcases h1 y ⟨by linarith, h3⟩ with h4 | h4
    · exact absurd h4 h.ne'
    · exact key k h4
  · rcases h2 y ⟨h3, by linarith⟩ with h4 | h4
    · exact absurd h4 h.ne'
    · exact key (k + 1) h4

/-- **A disk of `J`, read in `I`.** -/
theorem region_read (hS : SideStep) (R : Rest I J A B C T Φ Φc) {D : Chamber} (hD : D ∈ J.disks C true) :
    IsComp (I.strip \ ((I.pieces B true).1.trace ∪ (I.pieces B true).2.trace)) (read Φc '' D.U) ∧ read Φc '' D.U ⊆ pt '' I.gap B true ∧
      closure (read Φc '' D.U) = read Φc '' closure D.U := by
  have mI : 0 < I.modulus := R.grown.markI.2.2.2.1
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  have pI := R.properI
  have fI := Root79TailDeep.lineFinite_of R.traceI
  have fJ := Root79TailDeep.lineFinite_of R.traceJ
  have hcomp : IsComp (J.strip \ ((J.pieces C true).1.trace ∪ (J.pieces C true).2.trace)) D.U := hD.1
  have hlid := disk_lid mJ hD (disk_far R hD)
  -- the region as a set of the plane
  set V : Set ℂ := pt ⁻¹' D.U with hV
  have Vs : ∀ w ∈ V, w ∈ J.openStrip := fun w hw => by
    obtain ⟨z, hz, e⟩ := N79_1RulMov.disk_sub hD hw
    exact OnePoint.coe_injective e ▸ hz
  have Vg : ∀ w ∈ V, w ∈ J.gap C true := fun w hw => by
    obtain ⟨z, hz, e⟩ := hD.2.2.1 hw
    exact OnePoint.coe_injective e ▸ hz
  have VD : D.U = pt '' V := Subset.antisymm (fun x hx => by
    obtain ⟨z, hz, rfl⟩ := N79_1RulMov.disk_sub hD hx
    exact ⟨z, hx, rfl⟩) (by rintro _ ⟨z, hz, rfl⟩; exact hz)
  have UV : read Φc '' D.U = pt '' (Φ '' V) := by
    rw [VD, image_image, image_image]
    exact image_congr fun w hw => congrArg pt (R.closes.eq (Vs w hw))
  have Vo : IsOpen V := by
    obtain ⟨z, hz, e⟩ := hcomp
    have o1 : IsOpen (J.strip \ ((J.pieces C true).1.trace ∪ (J.pieces C true).2.trace)) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)).sdiff ((isClosed_trace _).union (isClosed_trace _))
    rw [hV, e]
    exact o1.connectedComponentIn.preimage OnePoint.continuous_coe
  have Dc : IsPreconnected D.U := by
    obtain ⟨z, hz, e⟩ := hcomp
    rw [e]; exact isPreconnected_connectedComponentIn
  have Dn : D.U.Nonempty := by
    obtain ⟨z, hz, e⟩ := hcomp
    exact ⟨z, by rw [e]; exact mem_connectedComponentIn hz⟩
  have gapI : read Φc '' D.U ⊆ pt '' I.gap B true := by
    rw [UV]
    exact image_mono (by rintro _ ⟨w, hw, rfl⟩; exact between_of hS R (Vs w hw) (Vg w hw))
  have cl : closure (read Φc '' D.U) = read Φc '' closure D.U := by
    have hc : ContinuousOn (read Φc) (closure D.U) := (cont_lid R.closes mJ).mono hlid
    refine Subset.antisymm ?_ hc.image_closure
    exact closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed
  refine ⟨comp_of ?_ (Dc.image _ ((cont_lid R.closes mJ).mono (subset_closure.trans hlid))) (Dn.image _) ?_ ?_, gapI, cl⟩
  · rw [UV]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (image_open R Vo Vs)
  · rw [UV]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hz := maps R (Vs w hw)
    have hg := between_of hS R (Vs w hw) (Vg w hw)
    refine ⟨⟨_, hz, rfl⟩, fun h => ?_⟩
    rcases (strip_pieces R.startI hz).1 h with h | h
    · exact Set.disjoint_left.1 (disjoint_compl_left (a := range (I.extendedLine B).pos)) (by rw [← pI.sides.2.2.2.1]; exact Or.inl hg.1) ((on_line R.endsI.1 R.endsI.2 fI hz).1 h)
    · obtain ⟨t, e⟩ := (on_line R.endsI.1 R.endsI.2 fI (deck_strip (-1) hz)).1 h
      refine N29_5.notMem_of_mem_down (N29_2.properLine_deck pI 1) hg.2 ⟨t, ?_⟩
      show deck 1 ((I.extendedLine B).pos t) = _
      rw [e, deck_back]
  · rintro x ⟨hx, ⟨z, hz, rfl⟩, hoff⟩
    have hz : z ∈ I.openStrip := hz
    rw [strip_pieces R.startI hz] at hoff
    have hoff1 : z ∉ range (I.extendedLine B).pos := fun h => hoff (Or.inl ((on_line R.endsI.1 R.endsI.2 fI hz).2 h))
    have hoff2 : z ∉ range (deck 1 ∘ (I.extendedLine B).pos) := by
      rintro ⟨t, e⟩
      have e : deck 1 ((I.extendedLine B).pos t) = z := e
      refine hoff (Or.inr ((on_line R.endsI.1 R.endsI.2 fI (deck_strip (-1) hz)).2 ⟨t, ?_⟩))
      rw [← e]; simp [deck]
    -- the point in the closed gap
    have zc : z ∈ closure (I.gap B true) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact closure_mono gapI hx
    rw [cl] at hx
    obtain ⟨q, hq, e⟩ := hx
    have hq' := hlid hq
    rw [lid_eq J mJ] at hq'
    obtain ⟨w, hw, rfl⟩ := hq'
    have e : Φc w = z := OnePoint.coe_injective e
    rcases hw.1.lt_or_eq with h0 | h0
    · rcases hw.2.lt_or_eq with h1 | h1
      · have hw1 : w ∈ J.openStrip := ⟨h0, h1⟩
        by_cases hm : pt w ∈ (J.pieces C true).1.trace ∪ (J.pieces C true).2.trace
        · exfalso
          rcases (strip_pieces R.startJ hw1).1 hm with ⟨u, hu, e1⟩ | ⟨u, hu, e1⟩
          · have h2 := R.on hu
            rw [e1] at h2
            exact hoff1 (e ▸ h2)
          · have h2 := R.on hu
            rw [e1] at h2
            obtain ⟨t, h3⟩ := h2
            refine hoff2 ⟨t, ?_⟩
            show deck 1 ((I.extendedLine B).pos t) = z
            have h4 : Φc (deck (-1) w) = deck (-1) z := by
              rw [R.closes.eq (deck_strip (-1) hw1), turn R hw1, ← R.closes.eq hw1, e]
            rw [h3]
            show deck 1 (Φc (deck (-1) w)) = z
            rw [h4, deck_back]
        · exact ⟨pt w, comp_closed hcomp ⟨hq, ⟨w, hw1, rfl⟩, hm⟩, congrArg pt e⟩
      · exact absurd (e ▸ (R.closes.edge w hw).1 h1) hz.2.ne
    · exfalso
      have ew : ((w.im : ℝ) : ℂ) * Complex.I = w := by apply Complex.ext <;> simp [← h0]
      obtain ⟨n, hn⟩ := inner_read R (y := w.im) (by rw [ew, e]; exact hz.1)
      rw [ew, e] at hn
      obtain ⟨G, hG⟩ := R.ordI
      rcases wall pI (below_one hG) (closure_mono inter_subset_left zc) (closure_mono inter_subset_right zc) hn with h | h
      · exact hoff1 h
      · exact hoff2 h

end IGBlueprint.Lib.N79_1Dmf
