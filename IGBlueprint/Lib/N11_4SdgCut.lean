import IGBlueprint.Lib.N11_4SdgDefs
import IGBlueprint.Lib.N11_4SdcDep

/-! # Node 11.4, the walk side: the walk is cut at the gate of the far box

`gt_eq`: the gate `V` at the far end is the gate `gt` of the box. `cut_mid`: a walk with the event `Mid` comes to the gate, and up to there it is its crossing, first part and arc.
`mid_iff`: for a walk which comes to the gate the event `Mid` and the pieces before the gate are those of the path up to the gate. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdj
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {c y : Curve} {Dm τ β : ℝ}

/-- Heights, labels and gate of the far box. -/
theorem gt_eq (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm) (hb : Boxed Φ.i Φ.b Φ.u) : ht Φ = Φ.h Φ.b ∧ Φ.V Φ.b = gt Φ := by
  have h1 : ht Φ = Φ.h Φ.b := ok.tied₁.deep.symm
  obtain ⟨g1, g2⟩ := act_box hb
  have hw : Φ.J₁.e.wallValue (Φ.J₁.p.wall Φ.s) ≠ 0 := by rw [B₁.at_, B₁.prof]; exact g2
  have k : Φ.F₁.F.box = (lbl Φ Φ.b).B := by
    rw [show lbl Φ Φ.b = Φ.J₁.A.edge Φ.J₁.h Φ.s from ok.tied₁.edges Φ.s]
    exact (B₁.ok.models.edgeBox Φ.J₁.h Φ.s hw).box
  refine ⟨h1, ?_⟩
  rw [(V_act g1).1]
  ext q
  rw [mem_gate, ← k, ← h1, ← B₁.at_]
  rfl

/-- The pieces of a curve which meets the first gate at `τ` and the far gate at `β`. -/
structure At (Φ : Strand A) (c : Curve) (τ β : ℝ) : Prop where
  hτ : τ ∈ I
  hβ : β ∈ Icc τ 1
  w : c.run τ ∈ Φ.W Φ.a
  ow : ∀ u ∈ I, u < τ → c.run u ∉ Φ.W Φ.a
  v : c.run β ∈ Φ.V Φ.b
  ov : ∀ u ∈ I, u < β → c.run u ∉ Φ.V Φ.b

theorem at_mid (G : Geo Φ) (h : Φ.Mid y c) (hn : Disjoint (Φ.path c).trace (Φ.V Φ.b)) : ∃ τ β, At Φ c τ β := by
  have cr := N11_3Fin.run_cont c
  obtain ⟨τ, hτ, w, ow, e⟩ := path_times G h.dep.hit
  have e2 := after_path hτ e
  obtain ⟨x, hx, h1, -, h3⟩ := seg_through cr hτ I1 (G.V_closed Φ.b)
  have hb : τ + (1 - τ) * x ∈ Icc τ 1 := ⟨by nlinarith [hx.1, hτ.2], by nlinarith [hx.2, hτ.2]⟩
  have e3 : Φ.arc c = seg c.run τ (τ + (1 - τ) * x) := by unfold Strand.arc; rw [e2]; exact h3
  have hv := h.hit
  rw [e3, (seg_ends cr hτ (mem_I hτ I1 hb)).2] at hv
  refine ⟨τ, _, hτ, hb, w, ow, hv, fun u hu hlt hV => ?_⟩
  rcases le_total u τ with h4 | h4
  · refine disjoint_left.1 hn ?_ hV
    rw [e]; exact (seg_mem cr I0 hτ hτ.1).2 ⟨u, ⟨hu.1, h4⟩, rfl⟩
  · rcases hτ.2.eq_or_lt with h5 | h5
    · subst h5
      have : u = 1 := le_antisymm hu.2 h4
      subst this; norm_num at hlt
    · have h6 : 0 < 1 - τ := sub_pos.2 h5
      refine h1 ((u - τ) / (1 - τ)) ⟨div_nonneg (sub_nonneg.2 h4) h6.le, (div_le_one h6).2 (by linarith [hu.2])⟩ ?_ ?_
      · rw [div_lt_iff₀ h6]; linarith
      · rw [mul_div_cancel₀ _ h6.ne', add_sub_cancel]; exact hV

/-- The path up to the far gate, and what is left. -/
theorem At.thr (G : Geo Φ) (h : At Φ c τ β) : c.through (Φ.V Φ.b) = seg c.run 0 β ∧ c.after (c.through (Φ.V Φ.b)) = seg c.run β 1 := by
  have cr := N11_3Fin.run_cont c
  have hβ : β ∈ I := mem_I h.hτ I1 h.hβ
  have h1 := hit_up cr I0 I1 hβ (G.V_closed Φ.b) (fun u hu _ h' => h.ov u hu h') h.v
  rw [← seg_run c] at h1
  refine ⟨h1, ?_⟩
  rw [h1]
  have h2 := rest_up cr I0 I1 hβ
  rwa [← seg_run c] at h2

theorem At.path (G : Geo Φ) (h : At Φ c τ β) : Φ.path c = seg c.run 0 τ := path_eq G h.hτ h.w h.ow
theorem At.arc (G : Geo Φ) (h : At Φ c τ β) : Φ.arc c = seg c.run τ β ∧ Φ.tail c = seg c.run β 1 :=
  arc_eq G h.hτ h.hβ h.v (fun u hu _ h' => h.ov u hu h') (h.path G)

/-- The path up to the far gate has the same pieces. -/
theorem At.same (G : Geo Φ) (h : At Φ c τ β) : Φ.path (c.through (Φ.V Φ.b)) = Φ.path c ∧ Φ.arc (c.through (Φ.V Φ.b)) = Φ.arc c := by
  have cr := N11_3Fin.run_cont c
  have hβ : β ∈ I := mem_I h.hτ I1 h.hβ
  have e1 : Φ.path (c.through (Φ.V Φ.b)) = seg c.run 0 τ := by
    rw [(h.thr G).1]
    exact hit_up cr I0 hβ ⟨h.hτ.1, h.hβ.1⟩ (G.W_closed Φ.a) (fun u hu _ h' => h.ow u hu h') h.w
  refine ⟨e1.trans (h.path G).symm, ?_⟩
  rw [(h.arc G).1]
  unfold Strand.arc
  rw [e1, (h.thr G).1, rest_up cr I0 hβ ⟨h.hτ.1, h.hβ.1⟩]
  exact hit_up cr h.hτ hβ ⟨h.hβ.1, le_rfl⟩ (G.V_closed Φ.b) (fun u hu _ h' => h.ov u hu h') h.v

theorem At.way (G : Geo Φ) (h : At Φ c τ β) : c.through (Φ.V Φ.b) = way (Φ.front c) (Φ.arc c) ∧ c.after (c.through (Φ.V Φ.b)) = Φ.tail c := by
  have cr := N11_3Fin.run_cont c
  have hβ : β ∈ I := mem_I h.hτ I1 h.hβ
  refine ⟨?_, (h.thr G).2.trans (h.arc G).2.symm⟩
  obtain ⟨σ, τ', β', hσ, hτ', -, e1, e2, e3, -, -⟩ := any_pieces G c
  have j : (Φ.out c).join (Φ.cross c) = Φ.path c := by rw [e3, e2, e1]; exact seg_join' cr I0 hτ' hσ
  show _ = ((Φ.out c).join (Φ.cross c)).join (Φ.arc c)
  rw [j, h.path G, (h.arc G).1, (h.thr G).1]
  exact (seg_join' cr I0 hβ ⟨h.hτ.1, h.hβ.1⟩).symm

/-- Everything before the far gate is read from path and arc. -/
theorem front_congr {c c' : Curve} (h : Φ.path c = Φ.path c') : Φ.cross c = Φ.cross c' ∧ Φ.front c = Φ.front c' := by
  have h1 : Φ.cross c = Φ.cross c' := by unfold Strand.cross; rw [h]
  exact ⟨h1, Prod.ext h1 (by show Φ.out c = Φ.out c'; unfold Strand.out; rw [h])⟩

theorem mid_congr {c c' : Curve} (h : Φ.path c = Φ.path c') (h' : Φ.arc c = Φ.arc c') (H : Φ.Mid y c) : Φ.Mid y c' := by
  have h2 := (front_congr h).1
  obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4, b5, b6⟩ := H
  rw [h] at a1 a2 a3 a4
  rw [h'] at b1 b2 b3 b4 b5 b6
  rw [h2] at b3
  exact ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4, b5, b6⟩

/-- A curve whose path up to the far gate has the event `Mid`. -/
theorem at_thr (G : Geo Φ) (hv : (c.through (Φ.V Φ.b)).finish ∈ Φ.V Φ.b) (H : Φ.Mid y (c.through (Φ.V Φ.b))) : ∃ τ β, At Φ c τ β := by
  have cr := N11_3Fin.run_cont c
  obtain ⟨β, hβ, h1, -, h3⟩ := seg_through cr I0 I1 (G.V_closed Φ.b)
  simp only [sub_zero, one_mul, zero_add] at h1 h3
  rw [← seg_run c] at h3
  rw [h3, (seg_ends cr I0 hβ).2] at hv
  obtain ⟨x, hx, k1, -, k3⟩ := seg_through cr I0 hβ (G.W_closed Φ.a)
  simp only [sub_zero, zero_add] at k1 k3
  have hit := H.dep.hit
  have hβx : β * x ∈ Icc 0 β := ⟨mul_nonneg hβ.1 hx.1, mul_le_of_le_one_right hβ.1 hx.2⟩
  have hτ : β * x ∈ I := mem_I I0 hβ hβx
  rw [h3] at hit
  have k4 : Φ.path (seg c.run 0 β) = seg c.run 0 (β * x) := k3
  rw [k4, (seg_ends cr I0 hτ).2] at hit
  refine ⟨β * x, β, hτ, ⟨hβx.2, hβ.2⟩, hit, fun u hu hlt => ?_, hv, h1⟩
  have h0 : 0 < β := lt_of_le_of_ne hβ.1 fun h => by rw [← h, zero_mul] at hlt; exact absurd hu.1 (not_le.2 hlt)
  have := k1 (u / β) ⟨div_nonneg hu.1 h0.le, (div_le_one h0).2 (hlt.le.trans hβx.2)⟩ (by rw [div_lt_iff₀ h0, mul_comm]; exact hlt)
  rwa [mul_div_cancel₀ _ h0.ne'] at this

/-- **A walk with the event `Mid` is cut at the gate.** -/
theorem cut_mid (G : Geo Φ) (hg : Φ.V Φ.b = gt Φ) (H : Φ.Mid y c) (hn : Disjoint (Φ.path c).trace (Φ.V Φ.b)) :
    c ∈ Hit Φ ∧ c.through (gt Φ) = way (Φ.front c) (Φ.arc c) ∧ c.after (c.through (gt Φ)) = Φ.tail c ∧
      Φ.Mid y (c.through (gt Φ)) := by
  obtain ⟨τ, β, h⟩ := at_mid G H hn
  have hβ : β ∈ I := mem_I h.hτ I1 h.hβ
  obtain ⟨e1, e2⟩ := h.way G
  obtain ⟨s1, s2⟩ := h.same G
  rw [show Hit Φ = {c | (c.through (gt Φ)).finish ∈ gt Φ} from rfl, ← hg]
  refine ⟨?_, e1, e2, mid_congr s1.symm s2.symm H⟩
  show (c.through (Φ.V Φ.b)).finish ∈ Φ.V Φ.b
  rw [(h.thr G).1, (seg_ends (N11_3Fin.run_cont c) I0 hβ).2]; exact h.v

/-- **The pieces before the gate are those of the path up to the gate.** -/
theorem thr_mid (G : Geo Φ) (hg : Φ.V Φ.b = gt Φ) (hc : c ∈ Hit Φ) (H : Φ.Mid y (c.through (gt Φ))) :
    Φ.Mid y c ∧ Φ.front (c.through (gt Φ)) = Φ.front c ∧ Φ.arc (c.through (gt Φ)) = Φ.arc c ∧
      c.through (gt Φ) = way (Φ.front c) (Φ.arc c) ∧ c.after (c.through (gt Φ)) = Φ.tail c := by
  unfold Hit at hc
  rw [← hg] at hc H ⊢
  obtain ⟨τ, β, h⟩ := at_thr G hc H
  obtain ⟨e1, e2⟩ := h.way G
  obtain ⟨s1, s2⟩ := h.same G
  exact ⟨mid_congr s1 s2 H, (front_congr s1).2, s2, e1, e2⟩

/-- At a boxed end the event `Arr` is `Mid` and the tube of the label. -/
theorem arr_iff (he : Φ.J₁.e = Φ.b) (hh : ht Φ = Φ.h Φ.b) (hb : Boxed Φ.i Φ.b Φ.u) :
    Φ.Arr y c ↔ Φ.Mid y c ∧ Φ.F₁.F.outer.follows (zoomEnd Φ.J₁.e (ht Φ) (Φ.tail c)) := by
  rw [he, hh]
  refine ⟨fun h => ⟨h.mid, h.boxed hb⟩, fun h => ⟨h.1, fun _ => h.2, fun hf => ?_, fun ht => ?_⟩⟩
  · exact absurd (act_box hb).1 (act_flat hf)
  · exfalso
    unfold N11_4Sde.Boxed at hb
    rw [ht.1] at hb
    exact lt_asymm hb ht.2

/-- The path of a walk seen as in `Seen` does not meet the far gate. -/
theorem path_off (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (hy : Before Φ y) (hb : Boxed Φ.i Φ.b Φ.u) {x m : Curve} {u : Curve × Curve}
    (S : Seen Φ x y u m) (h1 : Φ.front c = u) : Disjoint (Φ.path c).trace (Φ.V Φ.b) := by
  obtain ⟨c', s', hh, -, -, H, e1, -⟩ := S.walk
  have cr := N11_3Fin.run_cont c
  have key : ∀ c : Curve, (Φ.out c).join (Φ.cross c) = Φ.path c := fun c => by
    obtain ⟨σ, τ', β', hσ, hτ', -, e1, e2, e3, -, -⟩ := any_pieces G c
    rw [e3, e2, e1]; exact seg_join' (N11_3Fin.run_cont c) I0 hτ' hσ
  have e : Φ.path c = Φ.path c' := by
    rw [← key c, ← key c']
    have h2 := h1.trans e1.symm
    exact congrArg₂ Curve.join (congrArg Prod.snd h2) (congrArg Prod.fst h2)
  rw [e]
  refine (G.dj Φ.a).mono (N11_4Sdc.path_near G B₀ hy s' hh H.dep) ?_
  obtain ⟨g1, g2⟩ := act_box hb
  rw [show oth Φ.a = Φ.b from oth_A _, (V_act g1).1]
  intro q hq
  have h3 := (zoom_mem_near Φ.b (Φ.h Φ.b) _ _).1 (v_near (e' := Φ.b) (G.tube Φ.b g2) (mem_gate.1 hq))
  exact N11_4Rdn.near_mono (by linarith [G.pos]) h3

end IGBlueprint.Lib.N11_4Sdg
