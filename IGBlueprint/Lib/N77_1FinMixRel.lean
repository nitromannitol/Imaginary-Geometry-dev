import IGBlueprint.Lib.N77_1FinMixLine

/-!
# Node 77.1, mixtures: the relation between a pair of curves and the traversal of a lens

`Ordered x`: the pair has ordered lines. `Code j x c`: some code with the index `j` over ordered lines of `x` has the path `c`.
`code_iff`: these are the traversals of the scaled lenses with the index `j` of the held lift. `idx_dom`: the index fixes the
component and the traversal.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin.Lin

/-- A line as a passage. -/
def passOf (f : ℝ → ℂ) : Passage := ⟨univ,f,fun _ _ => 0,0⟩

/-- The curve below a line. -/
def pack (f : ℝ → ℂ) : Curve := (passOf f).packedLine.map expPacked

theorem pass_lifts {f : ℝ → ℂ} (hf : ProperLine f) : (passOf f).lifts (pack f) := ⟨⟨rfl,hf.cont,hf.inj,hf.lo,hf.hi⟩,rfl⟩

theorem pack_eq {a : Passage} {A : Curve} (h : a.lifts A) (c : ℝ ≃o ℝ) : pack (a.pos ∘ c) = A := by
  have ha := (proper_of_line h.1).1
  rw [←h.2]
  exact congrArg (fun C : Curve => C.map expPacked) (packed_time (a := a) (b := passOf (a.pos ∘ c)) ha c rfl)

/-- The pair has ordered lines. -/
def Ordered (x : DirectedPair) : Prop := ∃ f g : Ln, Core f g ∧ x.1 = pack f ∧ x.2 = pack g

theorem ordered_iff (x : DirectedPair) : Ordered x ↔ ∃ a b, orderedLifts a b x := by
  constructor
  · rintro ⟨f,g,h,h1,h2⟩
    exact ⟨passOf f,passOf g,by
      have := ordered_of_core (pass_lifts h.lf) (pass_lifts h.lg) h
      rwa [←h1,←h2] at this⟩
  · rintro ⟨a,b,h⟩
    have hc := core_of_ordered h
    exact ⟨⟨a.pos,hc.lf.cont⟩,⟨b.pos,hc.lg.cont⟩,hc,(pack_eq h.1 (OrderIso.refl ℝ)).symm,(pack_eq h.2.1 (OrderIso.refl ℝ)).symm⟩

/-- The pair has a code with the index `j` and the path `c`. -/
def Code' (j : ℕ) (x : DirectedPair) (c : Curve) : Prop :=
  ∃ (n : ℕ) (f g : Ln) (F : C(Hs,ℂ)) (r : RawCurve) (χ : C(unitInterval,ℝ)), Core f g ∧ denseSeq ℂ n ∈ Gap f (deck 1 ∘ f) ∧
    ChartOK n j f F ∧ PathOK g F r χ ∧ x.1 = pack f ∧ x.2 = pack g ∧ c = Curve.ofRaw r

/-- The lens has the index `j`, over the held lift of `A`. -/
def Has (A : Curve) (j : ℕ) (l : Lens) : Prop :=
  (l.incident (heldLift' A) ((heldLift' A).translate 1) ∧ l.scaled) ∧ idx l = j

variable {a b : Passage} {l l' : Lens} {j : ℕ} {x : DirectedPair} {c : Curve}

theorem exists_dense (_h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) : ∃ n, denseSeq ℂ n ∈ points l.dom := by
  obtain ⟨z,hz,hU⟩ := hl.2.1
  exact ((denseRange_denseSeq ℂ).exists_mem_open l.dom.isOpen ⟨z,hU ▸ mem_connectedComponentIn hz⟩)

/-- **The index fixes the component and the traversal.** -/
theorem idx_dom (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hs : l.scaled) (hl' : l'.incident a (a.translate 1))
    (hs' : l'.scaled) (hi : idx l = idx l') : l.dom = l'.dom ∧ l.traversal b.packedLine = l'.traversal b.packedLine := by
  have mem {l : Lens} (hl : l.incident a (a.translate 1)) (hs : l.scaled) : ∃ w ∈ points l.dom, Complex.exp w = planeList (idx l) := by
    obtain ⟨z,hz,-,h1⟩ := hs
    exact ⟨_,(lift_ok h hl).maps hz,h1⟩
  obtain ⟨w,hw,h1⟩ := mem hl hs
  obtain ⟨w',hw',h2⟩ := mem hl' hs'
  have e : w = w' := (bijOn_gap h.lf (below h)).injOn (dom_sub hl hw) (dom_sub hl' hw') (by rw [h1,h2,hi])
  subst e
  have hd : points l.dom = points l'.dom := by
    obtain ⟨z,hz,hU⟩ := hl.2.1
    obtain ⟨z',hz',hU'⟩ := hl'.2.1
    rw [hU] at hw ⊢
    rw [hU'] at hw' ⊢
    rw [connectedComponentIn_eq hw,connectedComponentIn_eq hw']
  refine ⟨TopologicalSpace.Opens.ext hd,?_⟩
  obtain ⟨n,hn⟩ := exists_dense h hl
  obtain ⟨c,F,r,χ,h3,h4,h5⟩ := has_path h hl hs hn
  rw [←h5]
  have h6 := path_unique (b := {b with pos := b.pos ∘ c}) (h.time (OrderIso.refl ℝ) c) hl' hs' (hd ▸ hn) (hi ▸ h3) h4
  rw [h6]
  exact congrArg _ (packed_time h.lg c rfl)

theorem held_core (h : Ordered x) : orderedLifts (heldLift' x.1) (relativeLift (heldLift' x.1) x.2) x := by
  obtain ⟨a,b,h⟩ := (ordered_iff x).1 h
  obtain ⟨hH,n,o,hn⟩ := held_spec h.1
  have hc := ((core_of_ordered h).trans n).time o (OrderIso.refl ℝ)
  exact (rel_spec (A := x.1) (B := x.2) (ordered_of_core hH (b := b.translate n) (trans_lifts h.2.1 n) (by rw [hn]; exact hc))).1

/-- A lens over some ordered lifts is a lens over the held lift. -/
theorem to_held (h : orderedLifts a b x) (hl : l.incident a (a.translate 1)) (hs : l.scaled) :
    ∃ l', Has x.1 (idx l) l' ∧ l'.traversal (relativeLift (heldLift' x.1) x.2).packedLine = l.traversal b.packedLine := by
  have hc := core_of_ordered h
  obtain ⟨hH,n,o,hn⟩ := held_spec h.1
  have pn := proper_deck hc.lf n
  have e : (a.translate n).translate 1 = {(a.translate n).translate 1 with pos := deck n ∘ (a.translate 1).pos} := by
    show Passage.mk _ _ _ _ = Passage.mk _ _ _ _
    congr 1
    show deck 1 ∘ deck n ∘ a.pos = deck n ∘ deck 1 ∘ a.pos
    rw [deck_comp,deck_comp,add_comm]
  have h1 := N36_2Fin.incident_dl (j := n) (a := a) (a' := a.translate n) (c := a.translate 1) (c' := (a.translate n).translate 1)
    hc.lf pn (proper_deck hc.lf 1) (proper_deck pn 1) rfl (congrArg Passage.pos e) hl
  have h2 : (N36_2Fin.dl l n).incident (heldLift' x.1) ((heldLift' x.1).translate 1) :=
    incident_time (a := a.translate n) (c := (a.translate n).translate 1) pn (proper_deck pn 1) o o hn
      (by show deck 1 ∘ (heldLift' x.1).pos = _; rw [hn]; rfl) h1.2
  have h3 := (rel_spec (A := x.1) (B := x.2) (ordered_of_core hH (b := b.translate n) (trans_lifts h.2.1 n) (by
    rw [hn]; exact (hc.trans n).time o (OrderIso.refl ℝ)))).2
  refine ⟨N36_2Fin.dl l n,⟨⟨h2,N36_2Fin.scaled_dl.2 hs⟩,?_⟩,?_⟩
  · unfold idx; rw [N36_2Fin.physical_dl]
  · rw [h3]
    exact trav_dl hl.1 h1.1 hc.lg (cross_of_core hc hl) n

/-- **The codes are the traversals of the lenses of the held lift.** -/
theorem code_iff (h : Ordered x) : Code' j x c ↔
    ∃ l, Has x.1 j l ∧ c = l.traversal (relativeLift (heldLift' x.1) x.2).packedLine := by
  constructor
  · rintro ⟨n,f,g,F,r,χ,hc,hn,hF,hr,h1,h2,rfl⟩
    have ho : orderedLifts (passOf f) (passOf g) x := by
      have := ordered_of_core (pass_lifts hc.lf) (pass_lifts hc.lg) hc
      rwa [←h1,←h2] at this
    obtain ⟨l,⟨hl,hs⟩,hd⟩ := (clauses (A := x.1) (B := x.2) ho).1 _ ⟨_,hn,rfl⟩
    have hn' : denseSeq ℂ n ∈ points l.dom := by rw [hd]; exact mem_connectedComponentIn hn
    have hV := image_eq (a := passOf f) (b := passOf g) hc hl hF hn'
    have hj : idx l = j := by
      have e (i : ℕ) : planeList i ∈ l.physical ↔ ∃ z, Complex.exp (F z) = planeList i := by
        show planeList i ∈ Complex.exp '' points l.dom ↔ _
        rw [←hV,←range_comp]; rfl
      refine le_antisymm (Nat.sInf_le ((e j).2 ?_)) (le_csInf ⟨j,(e j).2 ?_⟩ fun i hi => not_lt.1 fun hij => ?_)
      · exact hF.scale.imp fun z hz => hz.2
      · exact hF.scale.imp fun z hz => hz.2
      · obtain ⟨z,hz⟩ := (e i).1 hi
        exact hF.first i hij z hz
    subst hj
    have h3 := path_unique (a := passOf f) (b := passOf g) hc hl hs hn' hF hr
    obtain ⟨l',h4,h5⟩ := to_held ho hl hs
    exact ⟨l',h4,by rw [h5,h3]⟩
  · rintro ⟨l,⟨⟨hl,hs⟩,rfl⟩,rfl⟩
    have ho := held_core h
    have hc := core_of_ordered ho
    obtain ⟨n,hn⟩ := exists_dense hc hl
    obtain ⟨c,F,r,χ,h3,h4,h5⟩ := has_path hc hl hs hn
    have hc' := hc.time (OrderIso.refl ℝ) c
    exact ⟨n,⟨_,hc.lf.cont⟩,⟨_,hc'.lg.cont⟩,F,r,χ,hc',dom_sub hl hn,h3,h4,(pack_eq ho.1 (OrderIso.refl ℝ)).symm,(pack_eq ho.2.1 c).symm,h5.symm⟩

theorem code_ordered (h : Code' j x c) : Ordered x := by
  obtain ⟨n,f,g,F,r,χ,hc,-,-,-,h1,h2,-⟩ := h
  exact ⟨f,g,hc,h1,h2⟩

/-- A code of the pair with one index has one path. -/
theorem code_unique {c' : Curve} (h : Code' j x c) (h' : Code' j x c') : c = c' := by
  have ho := code_ordered h
  obtain ⟨l,⟨⟨h1,h2⟩,h3⟩,rfl⟩ := (code_iff ho).1 h
  obtain ⟨l',⟨⟨h1',h2'⟩,h3'⟩,rfl⟩ := (code_iff ho).1 h'
  exact (idx_dom (core_of_ordered (held_core ho)) h1 h2 h1' h2' (h3.trans h3'.symm)).2

end IGBlueprint.Lib.N77_1Fin
