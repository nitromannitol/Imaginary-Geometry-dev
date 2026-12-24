import IGBlueprint.Lib.N11_4SrgOrd

/-! # Node 11.4, the middle of a walk, the gate `1` at an end without a box: the path

`rest`: the path of a state is a first run along the flank, as far as the window of the first end goes, and a rest which is closed, has the launch point,
does not meet the first piece of the flank, and lies in `C`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Sdj (dir dir_cont dir_inj dir_ends turn_zero oth Geo)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N11_3Fin (I0 I1 seg_run seg_ends)
open IGBlueprint.Lib.N12_2Fin (tip)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

/-- At an end without a box the walk has already begun. -/
theorem sofar_of (h : Ready Φ N₀ B₀ z) (hb : ¬Boxed Φ.i Φ.a Φ.u) : Sofar Φ z.y z.u z.m ∧ z.d.launch ∉ wnd Φ Φ.a := by
  cases hz : z.μ with
  | fresh => exact absurd (h.fresh hz).1 hb
  | launch =>
    obtain ⟨e, -, h1, h2, -⟩ := h.launch hz
    exact ⟨h2, fun k => h1 (Or.inl (e ▸ k))⟩
  | idle =>
    obtain ⟨-, -, -, -, -, h1, h2⟩ := h.idle hz
    exact ⟨h2, fun k => h1 (Or.inl k)⟩

/-- **The rest of the path.** -/
theorem rest (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) (hb : ¬Boxed Φ.i Φ.a Φ.u) {b : Curve} {σ' τ' : ℝ}
    (Y : Slb Φ N C (frm Φ (flk Φ z.x z.y Φ.s)) b σ' τ') (far : ∀ p ∈ closure half, p ∉ wnd Φ Φ.a → p ∈ up Φ Φ.a '' C) :
    ∃ P₂ : Set Sph, IsClosed P₂ ∧ P₂ ⊆ z.P.trace ∧ z.d.launch ∈ P₂ ∧ P₂ ⊆ up Φ Φ.a '' C ∧ (∀ p ∈ z.P.trace, p ∈ P₂ ∨ p ∈ wal Φ z.y) ∧
      ∀ u ∈ Icc 0 τ', frm Φ (flk Φ z.x z.y Φ.s) u ∉ P₂ := by
  obtain ⟨φ, V, L, hw, -⟩ := h.lane
  obtain ⟨hS, hl⟩ := sofar_of h hb
  set w := way z.u z.m with hwd
  set η := flk Φ z.x z.y Φ.s with hη
  have ew : η.trace = wal Φ z.y := N11_4Sha.flk_wal z.x z.y
  have ws := h.way.simple
  have cr := N11_3Fin.run_cont w
  have hh : w.trace ⊆ closure half := N11_4Ssa.way_half h
  have on := N11_4Sha.way_wal G B (N11_4Ssa.first_of h) h.way hh h.link hb hS
  have w0 : w.run 0 = tip Φ.a := h.way.start.trans (turn_zero _)
  have Wo : IsOpen (wnd Φ Φ.a) := N10_9Fin.isOpen_near _ _
  -- the launch time
  obtain ⟨tl, htl, el⟩ := N11_4Ssa.way_trace h (N11_4Ssa.launch_mem h)
  have hP : z.P.trace = w.run '' Icc 0 tl := by
    have h1 : z.P = w.part 0 tl := by
      obtain ⟨⟨t', ht', e1⟩, -, e2, -⟩ := N11_4Ssn.thr ws (N11_4Ssa.way_trace h (N11_4Ssa.launch_mem h)) (N11_4Ssa.launch_ne G h)
      have e3 : (w.part 0 t').finish = w.run t' := (seg_ends cr I0 ht').2
      have e4 : t' = tl := ws ht' htl (by rw [el, ← e3, ← e2]; exact congrArg Curve.finish e1)
      exact e1.symm.trans (by rw [e4])
    rw [h1]; exact N15_1.trace_part w le_rfl htl.1 htl.2
  -- the first time outside the window
  have sl : Icc 0 tl ⊆ I := Icc_subset_Icc le_rfl htl.2
  have K : IsCompact (Icc 0 tl ∩ w.run ⁻¹' (wnd Φ Φ.a)ᶜ) :=
    isCompact_Icc.of_isClosed_subset ((cr.mono sl).preimage_isClosed_of_isClosed isClosed_Icc Wo.isClosed_compl) inter_subset_left
  obtain ⟨v₀, ⟨hv, hv'⟩, least⟩ := K.exists_isLeast ⟨tl, ⟨htl.1, le_rfl⟩, by show w.run tl ∉ _; rw [el]; exact hl⟩
  have vI := sl hv
  have bef : ∀ v ∈ Ico 0 v₀, w.run v ∈ wnd Φ Φ.a := fun v hv1 => by
    by_contra k
    exact absurd (least ⟨⟨hv1.1, hv1.2.le.trans hv.2⟩, k⟩) (not_le.2 hv1.2)
  have v0 : 0 < v₀ := lt_of_le_of_ne hv.1 fun e => hv' (by rw [← e, w0]; exact N12_2Fin.tip_near _ _)
  have onI : ∀ v ∈ Ico 0 v₀, w.run v ∈ η.trace := fun v hv1 => ew ▸ on ⟨⟨v, ⟨hv1.1, hv1.2.le.trans vI.2⟩, rfl⟩, bef v hv1⟩
  have onC : ∀ v ∈ Icc 0 v₀, w.run v ∈ η.trace := fun v hv1 => by
    have c1 : ContinuousOn w.run (closure (Ico 0 v₀)) := by rw [closure_Ico v0.ne]; exact cr.mono (Icc_subset_Icc le_rfl vI.2)
    have := c1.image_closure (mem_image_of_mem w.run (by rw [closure_Ico v0.ne]; exact hv1 : v ∈ closure (Ico 0 v₀)))
    exact closure_minimal (by rintro _ ⟨v, hv, rfl⟩; exact onI v hv) (N9_8.isClosed_trace η) this
  have iη := frm_inj Φ L.simple
  have cη := frm_cont Φ η
  have ex : ∀ v ∈ Icc 0 v₀, ∃ u ∈ I, frm Φ η u = w.run v := fun v hv1 => (frm_trace Φ η).1 (onC v hv1)
  choose! k k1 k2 using ex
  have ck : ContinuousOn k (Icc 0 v₀) := inv_cont isCompact_Icc cη iη k1 ((cr.mono (Icc_subset_Icc le_rfl vI.2)).congr fun v hv1 => k2 v hv1)
  have k0 : k 0 = 0 := iη (k1 0 ⟨le_rfl, hv.1⟩) I0 (by rw [k2 0 ⟨le_rfl, hv.1⟩, w0, frm_zero Φ L.chord])
  have kv : τ' < k v₀ := by
    by_contra c
    have := Y.win (k v₀) ⟨(k1 v₀ ⟨hv.1, le_rfl⟩).1, not_lt.1 c⟩
    rw [k2 v₀ ⟨hv.1, le_rfl⟩] at this
    exact hv' this
  -- the first piece of the flank is run before
  have first : ∀ u ∈ Icc 0 (k v₀), ∃ v ∈ Icc 0 v₀, w.run v = frm Φ η u := fun u hu => by
    obtain ⟨v, hv1, e⟩ := intermediate_value_Icc hv.1 ck ⟨by rw [k0]; exact hu.1, hu.2⟩
    exact ⟨v, hv1, by rw [← k2 v hv1, e]⟩
  have sr : Icc v₀ tl ⊆ I := fun v hv1 => ⟨hv.1.trans hv1.1, hv1.2.trans htl.2⟩
  have old : ∀ u ∈ Icc 0 (k v₀), ∀ v ∈ Icc v₀ tl, w.run v = frm Φ η u → u = k v₀ := fun u hu v hv1 e => by
    obtain ⟨v', h1, h2⟩ := first u hu
    have h3 : v' = v := ws ⟨h1.1, h1.2.trans vI.2⟩ (sr hv1) (h2.trans e.symm)
    have h4 : v' = v₀ := le_antisymm h1.2 (h3 ▸ hv1.1)
    exact iη ⟨hu.1, hu.2.trans (k1 v₀ ⟨hv.1, le_rfl⟩).2⟩ (k1 v₀ ⟨hv.1, le_rfl⟩) (by rw [k2 v₀ ⟨hv.1, le_rfl⟩, ← h2, h4])
  refine ⟨w.run '' Icc v₀ tl, (isCompact_Icc.image_of_continuousOn (cr.mono sr)).isClosed, ?_, ⟨tl, ⟨hv.2, le_rfl⟩, el⟩, ?_, ?_, ?_⟩
  · rw [hP]; exact image_mono (Icc_subset_Icc hv.1 le_rfl)
  · rintro _ ⟨v, hv1, rfl⟩
    by_cases c : w.run v ∈ wnd Φ Φ.a
    · obtain ⟨u, hu, e⟩ := (frm_trace Φ η).1 (ew.symm ▸ on ⟨⟨v, sr hv1, rfl⟩, c⟩ : w.run v ∈ η.trace)
      rw [← e]
      refine Y.inC u ⟨?_, hu.2⟩
      by_contra c'
      have := old u ⟨hu.1, (not_le.1 c').le.trans kv.le⟩ v hv1 e.symm
      linarith [not_le.1 c']
    · exact far _ (hh ⟨v, sr hv1, rfl⟩) c
  · intro p hp
    rw [hP] at hp
    obtain ⟨v, hv1, rfl⟩ := hp
    rcases le_total v₀ v with c | c
    · exact Or.inl ⟨v, ⟨c, hv1.2⟩, rfl⟩
    · exact Or.inr (ew ▸ onC v ⟨hv1.1, c⟩)
  · rintro u hu ⟨v, hv1, e⟩
    have := old u ⟨hu.1, hu.2.trans kv.le⟩ v hv1 e
    linarith [hu.2]

end IGBlueprint.Lib.N11_4Srg
