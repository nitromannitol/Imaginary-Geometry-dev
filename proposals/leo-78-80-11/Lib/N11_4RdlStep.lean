import IGBlueprint.Lib.N11_4RdlBox
import IGBlueprint.Lib.N11_4RdlDefs
import IGBlueprint.Lib.N11_4RdmRoot
import IGBlueprint.Lib.N11_4TspRed

/-! # Node 11.4, `LivePart`: the pieces of the redrawn chord for ALL walks in `liveS`

`box_step`: for a walk with the record of a live walk the region between the shields meets the middle box at the top. This is the only
thing for which `redrawPiecesC` needs that the redrawn chord charges the test. So `redrawPiecesS`: its conclusion holds for every walk in
`liveS`, not only in `live`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.R11w IGBlueprint.R11w.Rdm IGBlueprint.R11w.Crl IGBlueprint.R11w.Jn IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec
open IGBlueprint.R11w.Wall IGBlueprint.Root11_4Redraw

variable {A : Scheme} {p : Profile} {L D : ℝ} {J₀ J₁ : Junction} {D₀ D₁ : ℝ}

/-- **The box step**, for two walks with one record. -/
theorem box_of_middle (hA : ∀ e, (A e).valid p e L) (hB : Based p L A J₀ J₁) {C : Copy A} (T : Tied p L J₀ J₁ C D D₀ D₁)
    {w w' : Walks} (hw : w ∈ C.wTest p L D) (hw' : w' ∈ C.wTest p L D)
    (hr : (recEnds C p L D w').1 = (recEnds C p L D w).1) {x : Curve} (hx : x ∈ C.mTest L D true false)
    (hxo : x.openTrace ⊆ reg (shields w')) :
    ∃ q ∈ reg (shields w), dilation (Real.exp (-h₁ J₁ D₁)) q ∈ (box₁ J₁).box.area := by
  have ok := hB.ends.ok₁
  have eL : J₁.L = L := hB.ends.scale.symm.trans hB.len
  have ep : J₁.p = p := hB.ends.profile.symm.trans hB.prof
  have hL : 0 < L := eL ▸ ok.pos
  have hD : 40 * L < D := by linarith [T.clear.1]
  have eh : h₁ J₁ D₁ = D₁ + J₁.a * L := by rw [← eL]; rfl
  have hv : (J₁.A.mid J₁.i).B.valid := (ok.valid.1 J₁.i).1
  have hf := hx.2 .top
  rw [T.lab₁, T.hgt₁, eh] at hf
  have hU : Uses (J₁.A.mid J₁.i) .top (zoomEnd .top (D₁ + J₁.a * L) x) := ⟨half_zoom hx.1.1 _ _, simple_zoom _ _ hx.1.2.1, hf⟩
  obtain ⟨hconn, ⟨q, hq, hqo, hqv⟩, ⟨q', hq', hqe⟩, -⟩ := rest_facts hv hx.1 hf.1
  have off : ∀ w ∈ C.wTest p L D, Disjoint (rest (J₁.A.mid J₁.i).B .top (D₁ + J₁.a * L) x) (tips C p L D w .top) := fun w hw => by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨s, hs⟩ := mem_iUnion.1 h
    exact mid_off ok C hB.lab₁ ep hB.top eL T.edge₁ T.deep₁ hA hD hw hx.1 hU s hz hs
  -- the point on the box is high
  have qtop : low 0 (End.top.turn q) := by
    have hg : q ∈ (J₁.A.mid J₁.i).gate .top (D₁ + J₁.a * L) := ⟨_, hqv, dil_cancel _ q⟩
    have h1 := gate_low hv (hB.top ▸ eL ▸ (ok.valid.1 J₁.i)).2.1 hL .top hg
    have h2 : L < D₁ + J₁.a * L := by nlinarith [T.low₁, (Nat.cast_nonneg J₁.a : (0:ℝ) ≤ J₁.a)]
    exact low_mono (by linarith) h1
  have hS := hw.1.1
  have hS' := hw'.1.1
  have hqS' : q ∈ reg (shields w') := hxo hqo
  -- it is not on the shields of `w`
  have hqS : q ∉ pair (shields w) := by
    intro h
    obtain ⟨s, hs⟩ := mem_pair.1 h
    rcases (split_mem (split_walk hL hA C hD hw s)).1 hs with ⟨e, k⟩ | k
    · cases e
      · exact not_both (by decide : End.top ≠ .bottom) qtop (tips_low hL hA C hD hw (mem_iUnion.2 ⟨s, k⟩))
      · exact disjoint_left.1 (off w hw) hq (mem_iUnion.2 ⟨s, k⟩)
    · rw [← same_between hr s] at k
      exact disjoint_left.1 (reg_off hS') hqS' (mem_pair.2 ⟨s, (split_mem (split_walk hL hA C hD hw' s)).2 (Or.inr k)⟩)
  have sub : ∀ e, tips C p L D w e ⊆ pair (shields w) := fun e z h => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 h
    exact mem_pair.2 ⟨s, (split_mem (split_walk hL hA C hD hw s)).2 (Or.inl ⟨e, hs⟩)⟩
  have hT : pair (shields w) ∩ (tips C p L D w .top ∪ tips C p L D w' .top) = tips C p L D w .top := by
    ext z
    constructor
    · rintro ⟨h, k | k⟩
      exacts [k, pair_tips hL hA C hD hw hw' hr h k]
    · exact fun h => ⟨sub _ h, Or.inl h⟩
  have hBt : (pair (shields w) ∪ (tips C p L D w .top ∪ tips C p L D w' .top)) ∩ (tips C p L D w .bottom ∪ tips C p L D w' .bottom) =
      tips C p L D w .bottom := by
    have lo : ∀ {e z}, z ∈ tips C p L D w e ∪ tips C p L D w' e → low 0 (e.turn z) := fun h =>
      h.elim (tips_low hL hA C hD hw) (tips_low hL hA C hD hw')
    ext z
    constructor
    · rintro ⟨h | h, k⟩
      · exact k.elim id fun k => pair_tips hL hA C hD hw hw' hr h k
      · exact (not_both (by decide : End.top ≠ .bottom) (lo h) (lo k)).elim
    · exact fun h => ⟨Or.inl (sub _ h), Or.inl h⟩
  refine ⟨q, region_transfer hS hS' ((closed_tips C w .top).union (closed_tips C w' .top))
    ((closed_tips C w .bottom).union (closed_tips C w' .bottom)) (hT ▸ tips_conn hL hA C hD hw .top)
    (hBt ▸ tips_conn hL hA C hD hw .bottom) ?_ l_off (P := rest (J₁.A.mid J₁.i).B .top (D₁ + J₁.a * L) x ∪ Far .top) (Q := Far .bottom)
    ?_ (far_conn _) ?_ ?_ (Or.inl hq) (Or.inr (l_far _)) ?_ (l_far _) hqS' hqS, ?_⟩
  · intro z hz
    obtain ⟨s, hs⟩ := mem_pair.1 hz
    rcases (split_mem (split_walk hL hA C hD hw' s)).1 hs with ⟨e, k⟩ | k
    · cases e
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨s, k⟩))
      · exact Or.inl (Or.inr (Or.inr (mem_iUnion.2 ⟨s, k⟩)))
    · rw [same_between hr s] at k
      exact Or.inl (Or.inl (mem_pair.2 ⟨s, (split_mem (split_walk hL hA C hD hw s)).2 (Or.inr k)⟩))
  · refine hconn.union q' hq' ?_ (far_conn _)
    show ¬ low 0 (End.top.turn q')
    rw [hqe]; exact not_low_pole
  · refine Disjoint.union_left (Disjoint.union_right (off w hw) (off w' hw')) (disjoint_left.2 fun z hz h => hz ?_)
    exact h.elim (tips_low hL hA C hD hw) (tips_low hL hA C hD hw')
  · refine disjoint_left.2 fun z hz h => hz ?_
    exact h.elim (tips_low hL hA C hD hw) (tips_low hL hA C hD hw')
  · exact fun h => not_both (by decide : End.top ≠ .bottom) qtop h
  · have e3 : (box₁ J₁).box = (J₁.A.mid J₁.i).B := (ok.models.midBox J₁.i).box
    have e2 : dilation (Real.exp (-h₁ J₁ D₁)) q = zm .top (D₁ + J₁.a * L) q := by
      rw [eh]
      show _ = dilation (Real.exp (-(1 * (D₁ + J₁.a * L)))) q
      rw [one_mul]
    rw [e3, e2]
    exact image_mono (sep_subset _ _) hqv

/-- **The box step for `liveS`.** -/
theorem box_step {k : ℝ} (hk : ordinary k) (h1 : p.one = none) (hA : ∀ e, (A e).valid p e L) (hB : Based p L A J₀ J₁) {C : Copy A}
    (T : Tied p L J₀ J₁ C D D₀ D₁) {w : Walks} (hw : w ∈ liveS C p k L D) :
    ∃ q ∈ (redrawData k p (shields w)).region, dilation (Real.exp (-h₁ J₁ D₁)) q ∈ (box₁ J₁).box.area := by
  obtain ⟨h, w', hw', hr⟩ := hw
  obtain ⟨x, hx, hxo⟩ : ∃ x ∈ C.mTest L D true false, x.openTrace ⊆ (redrawData k p (shields w')).region := by
    by_contra hn
    push Not at hn
    exact hw'.2 (measure_mono_null hn (ae_iff.1 (open_trace hk h1 hw'.1.1.1)))
  exact box_of_middle hA hB T h hw'.1 hr hx hxo

/-- **The pieces of the redrawn chord for all walks in `liveS`**: `redrawPiecesC` with `liveS` for `live`. -/
theorem redrawPiecesS {k : ℝ} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (hA : ∀ e, (A e).valid p e L)
    (hB : Based p L A J₀ J₁) :
    ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → ∀ w ∈ liveS C p k L D,
      ∃ (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
        (∀ s, -2 < r₀ s) ∧ (∀ s, -2 < r₁ s) ∧ (∀ s, Measurable (ρ s)) ∧
        RedrawnMiddle k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧
        ReadUpR k J₀ J₁ (redrawData k p (shields w)) (flanks w) D₀ D₁ (p.redraw k (shields w))
          (C.mTest L D true false) (C.middle L D true) := by
  have E := hB.ends
  obtain ⟨Du, hup⟩ := read_up_redraw_unif hk hp E.ok₀ E.ok₁ hB.bot hB.top
  refine ⟨max Du (100 * J₀.L + |J₀.H| + |J₁.H| + 1), ?_⟩
  intro C D D₀ D₁ hD T w hw
  have h0 := hD.trans T.low₀
  have h1' := hD.trans T.low₁
  have hS : usable (shields w) := hw.1.1.1
  have gt := redrawWeight_gt hk hp
  have op := open_trace hk h1 hS
  refine ⟨fun s => s.select (p.redrawWeight k .left) (p.redrawWeight k .right),
    fun s => s.select (p.redrawWeight k .left) (p.redrawWeight k .right),
    fun s _ => s.select (p.redrawWeight k .left) (p.redrawWeight k .right), 1,
    |p.redrawWeight k .left| + |p.redrawWeight k .right|, ?_, ?_, fun _ => measurable_const, ?_, ?_⟩
  · intro s; cases s
    exacts [gt .left, gt .right]
  · intro s; cases s
    exacts [gt .left, gt .right]
  · have fl₀ := flanks_tied E.ok₀ hB.lab₀ hB.prof hB.bot hB.len T.edge₀ T.deep₀ hw.1.1 (hw.1.2 .bottom)
    have fl₁ := flanks_tied E.ok₁ hB.lab₁ (E.profile.symm.trans hB.prof) hB.top (E.scale.symm.trans hB.len) T.edge₁ T.deep₁
      hw.1.1 (hw.1.2 .top)
    filter_upwards [redraw_departed hk hp h1 hS E.ok₀ D₀, N11_4Tsp.redraw_stub hk hp h1 hS E.ok₀ D₀] with u hu hst
    exact mid_ok E hB.bot hB.top hS (redraw_good hk hp hS).1 ((le_max_right _ _).trans h0) ((le_max_right _ _).trans h1')
      fl₀ fl₁ (box_step hk h1 hA hB T hw) hu hst
  · exact hup (shields w) hS D₀ D₁ ((le_max_left _ _).trans h0) ((le_max_left _ _).trans h1') A C L D true T.lab₀ T.lab₁ T.hgt₀
      T.hgt₁ (flanks w) (op.mono fun x hx _ => hx)

end IGBlueprint.Lib.N11_4Rdl
