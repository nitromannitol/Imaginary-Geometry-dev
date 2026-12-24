import IGBlueprint.Lib.N11_4ShgEnv

/-! # Node 11.4, the rule of a walk: the conditions on the path which follow the flank

`carry`: that a path repeats a second curve up to a time after which it keeps off a window is seen on the recorded part of this curve. `free_a`, `free_b`: the
clauses at an end without a box are the same for two environments which the reference does not distinguish. `keep_carry`: so is `Keep`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref Env see Sofar)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)

local notation "I" => unitInterval

theorem carry {F F' : ℝ → Sph} (cF : ContinuousOn F I) (cF' : ContinuousOn F' I) {p q p' q' : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hp' : p' ∈ I) (hq' : q' ∈ I)
    (h : p ≤ q) (h' : p' ≤ q') (e : seg F p q = seg F' p' q') {Z : Set Sph} (off : ∀ u ∈ Icc q 1, F u ∉ Z) {m : Curve}
    (H : ∃ d, d.Prefix m ∧ Disjoint (m.after d).trace Z ∧ d.Prefix (seg F p 1)) :
    ∃ d, d.Prefix m ∧ Disjoint (m.after d).trace Z ∧ d.Prefix (seg F' p' 1) := by
  have cm := N11_3Fin.run_cont m
  have em : m = seg m.run 0 1 := seg_run m
  obtain ⟨d, d1, d2, d3⟩ := H
  have h1 : ∃ d, d.Prefix (seg m.run 0 1) ∧ d.Prefix (seg F p 1) ∧ Disjoint ((seg m.run 0 1).after d).trace Z := ⟨d, em ▸ d1, d3, by rw [← em]; exact d2⟩
  obtain ⟨u, hu, d3, d2⟩ := (prefix_iff cm I0 I1 zero_le_one).1 h1
  obtain ⟨v, hv, ev⟩ := (prefix_seg cF hp I1 hp.2).1 d3
  have back : ∀ t ∈ I, (∀ s ∈ Icc t 1, m.run s ∉ Z) → (seg m.run 0 t).Prefix (seg F' p' 1) →
      ∃ d, d.Prefix m ∧ Disjoint (m.after d).trace Z ∧ d.Prefix (seg F' p' 1) := fun t ht h1 h2 => by
    obtain ⟨d, a1, a2, a3⟩ := (prefix_iff (P := fun d => d.Prefix (seg F' p' 1)) (Z := Z) cm I0 I1 zero_le_one).2 ⟨t, ht, h2, h1⟩
    rw [← em] at a1 a3
    exact ⟨d, a1, a3, a2⟩
  rcases le_or_gt v q with hvq | hvq
  · obtain ⟨v', hv', -, e1, -⟩ := seg_move cF cF' hp hq hp' hq' h' e ⟨hv.1, hvq⟩
    exact back u hu d2 (by rw [ev, e1]; exact (prefix_seg cF' hp' I1 hp'.2).2 ⟨v', ⟨hv'.1, hv'.2.trans hq'.2⟩, rfl⟩)
  · have hvI : v ∈ I := mem_I hp I1 hv
    obtain ⟨t, ht, -, e1, e2⟩ := seg_move cF cm hp hvI I0 hu hu.1 ev.symm ⟨h, hvq.le⟩
    have htI : t ∈ I := mem_I I0 hu ht
    refine back t htI (fun s hs => ?_) (by rw [← e1, e]; exact (prefix_seg cF' hp' I1 hp'.2).2 ⟨q', ⟨h', hq'.2⟩, rfl⟩)
    rcases le_total s u with h2 | h2
    · obtain ⟨z, hz, e3, -⟩ := seg_move cm cF htI hu hq hvI hvq.le e2.symm ⟨hs.1, h2⟩
      rw [e3]; exact off z ⟨hz.1, hz.2.trans hv.2⟩
    · exact d2 s ⟨h2, hs.2⟩

variable {A : Scheme} {Φ : Strand A} {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {Y Y' : Curve} {y y' : Env} {K : Ref → Curve} {θ β θ' β' : ℝ}

theorem twin_flat {e : End} (h : Twin Φ.i e Φ.u) : ¬Flat Φ.i e Φ.u := fun hf => by
  obtain ⟨h1, h2⟩ := h
  unfold Flat at hf; rw [h1] at hf
  exact h2.ne' hf

/-- The flank after the first gate, at an end where the walk repeats the first one. -/
theorem tail_a (G₀ : Geo Φ) (hi : Φ.i = false) (hY : Before Φ Y) {ω : ℝ} (hω : ω ∈ I) (h1 : fh Φ Y ω ∈ Φ.W Φ.a) (h2 : ∀ u ∈ I, u < ω → fh Φ Y u ∉ Φ.W Φ.a) :
    Φ.path (Φ.a.outward Y) = seg (fh Φ Y) 0 ω ∧ (Φ.a.outward Y).after (Φ.path (Φ.a.outward Y)) = seg (fh Φ Y) ω 1 := by
  have F := flk hY
  have e : Φ.a.outward Y = seg (fh Φ Y) 0 1 := by
    have : Φ.a.outward Y = Y.rev := by unfold Strand.a; rw [hi]; rfl
    rw [this, fh_down hi, seg_flip, sub_zero, sub_self]
    exact (congrArg Curve.rev (seg_run Y)).trans (seg_rev (N11_3Fin.run_cont Y) I0 I1)
  have e1 : Φ.path (Φ.a.outward Y) = seg (fh Φ Y) 0 ω := by
    rw [e]; exact hit_up F.cont I0 I1 hω (G₀.W_closed _) (fun u hu _ h => h2 u hu h) h1
  refine ⟨e1, ?_⟩
  rw [e1, e]; exact rest_up F.cont I0 I1 hω

/-- The clause of `Sofar` and `Mid` at the first end. -/
theorem free_a (G₀ : Geo Φ) (hY : Before Φ Y) (hY' : Before Φ Y') (H : Trk Φ Y θ β) (H' : Trk Φ Y' θ' β') (e : seg (fh Φ Y) θ β = seg (fh Φ Y') θ' β')
    (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) {m : Curve}
    (h : ∃ d, d.Prefix m ∧ Disjoint (m.after d).trace (wnd Φ Φ.a) ∧ (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward Y).after (Φ.path (Φ.a.outward Y))))) :
    ∃ d, d.Prefix m ∧ Disjoint (m.after d).trace (wnd Φ Φ.a) ∧ (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward Y').after (Φ.path (Φ.a.outward Y')))) := by
  obtain ⟨d, d1, d2, d3, d4⟩ := h
  by_cases ht : Twin Φ.i Φ.a Φ.u
  · have F := flk hY
    have F' := flk hY'
    obtain ⟨ω, hω, a1, a2, -⟩ := H.hit hb
    obtain ⟨ω', hω', a1', a2', -⟩ := H'.hit hb
    have ωI := mem_I H.memθ H.memβ hω
    have ωI' := mem_I H'.memθ H'.memβ hω'
    obtain ⟨u, hu, e1, e2, e3⟩ := seg_move F.cont F'.cont H.memθ H.memβ H'.memθ H'.memβ H'.lt.le e hω
    have uI := mem_I H'.memθ H'.memβ hu
    have h1 : ω' ≤ u := not_lt.1 fun hlt => a2' u uI hlt (e1 ▸ a1)
    have h2 : u = ω' := by
      obtain ⟨v, hv, e4, -⟩ := seg_move F'.cont F.cont H'.memθ uI H.memθ ωI hω.1 e2.symm ⟨hω'.1, h1⟩
      have h3 : ω ≤ v := not_lt.1 fun hlt => a2 v (mem_I H.memθ ωI hv) hlt (e4 ▸ a1')
      have h4 : v = ω := le_antisymm hv.2 h3
      exact F'.inj uI ωI' (by rw [e4, h4, ← e1])
    subst h2
    have t1 := (tail_a G₀ ht.1 hY ωI a1 a2).2
    have t2 := (tail_a G₀ ht.1 hY' ωI' a1' a2').2
    obtain ⟨d, d1, d2, d4⟩ := carry F.cont F'.cont ωI H.memβ ωI' H'.memβ hω.2 hω'.2 e3 (Z := wnd Φ Φ.a)
      (fun z hz h => disjoint_left.1 (wnd_dj' G₀) h (H.nb z hz)) ⟨d, d1, d2, t1 ▸ d4 ht⟩
    exact ⟨d, d1, d2, fun hf => absurd hf (twin_flat ht), fun _ => t2.symm ▸ d4⟩
  · exact ⟨d, d1, d2, d3, fun h => absurd h ht⟩

/-- The clause of `Mid` at the far end. -/
theorem free_b (G₀ : Geo Φ) (hY : Before Φ Y) (hY' : Before Φ Y') (H : Trk Φ Y θ β) (H' : Trk Φ Y' θ' β') (e : seg (fh Φ Y) θ β = seg (fh Φ Y') θ' β')
    {m : Curve}
    (h : ∃ d, d.Prefix m ∧ Disjoint (m.after d).trace (wnd Φ Φ.b) ∧ (Flat Φ.i Φ.b Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.b Φ.u → d.Prefix ((Φ.b.outward Y).after (N14_1.cutToRead Φ.b (Φ.V Φ.b) Y)))) :
    ∃ d, d.Prefix m ∧ Disjoint (m.after d).trace (wnd Φ Φ.b) ∧ (Flat Φ.i Φ.b Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.b Φ.u → d.Prefix ((Φ.b.outward Y').after (N14_1.cutToRead Φ.b (Φ.V Φ.b) Y'))) := by
  obtain ⟨d, d1, d2, d3, d4⟩ := h
  by_cases ht : Twin Φ.i Φ.b Φ.u
  · have F := flk hY
    have F' := flk hY'
    have e1 : seg (fun u => fh Φ Y (1 - u)) (1 - β) (1 - θ) = seg (fun u => fh Φ Y' (1 - u)) (1 - β') (1 - θ') := by
      rw [seg_flip, seg_flip, sub_sub_cancel, sub_sub_cancel, sub_sub_cancel, sub_sub_cancel, ← seg_rev F.cont H.memθ H.memβ, e, seg_rev F'.cont H'.memθ H'.memβ]
    obtain ⟨d, d1, d2, d4⟩ := carry (flip_cont F.cont) (flip_cont F'.cont) (flip_mem H.memβ) (flip_mem H.memθ) (flip_mem H'.memβ) (flip_mem H'.memθ)
      (by linarith [H.lt]) (by linarith [H'.lt]) e1 (Z := wnd Φ Φ.b)
      (fun z hz h => disjoint_left.1 (wnd_dj' G₀) (H.na (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩) h) ⟨d, d1, d2, H.far ht ▸ d4 ht⟩
    exact ⟨d, d1, d2, fun hf => absurd hf (twin_flat ht), fun _ => (H'.far ht).symm ▸ d4⟩
  · exact ⟨d, d1, d2, d3, fun h => absurd h ht⟩

/-- **`Keep` is seen by the reference.** -/
theorem keep_carry (T : N11_4Sch.Site Φ Dm) (hK : RecOK Φ G K) (hy : y.1 ∈ goodV Φ G) (hy' : y'.1 ∈ goodV Φ G) (es : see y = see y') {m : Curve}
    (h : Keep Φ (resY Φ.i y.1) y.2 m) : Keep Φ (resY Φ.i y'.1) y'.2 m := by
  have e1 : y.2.1 = y'.2.1 := (Prod.ext_iff.1 es).2
  obtain ⟨θ, β, H, e⟩ := hK.trk y hy
  obtain ⟨θ', β', H', e'⟩ := hK.trk y' hy'
  rcases h with ⟨hb, h⟩ | h
  · exact Or.inl ⟨hb, by rw [← e1]; exact h⟩
  · refine Or.inr ⟨h.fin, ⟨fun hb => ?_, fun hb => ?_⟩, h.off⟩
    · rw [← e1]; exact h.sofar.boxed hb
    · exact free_a T.geo hy.2.1 hy'.2.1 H H' (by rw [e, e', es]) hb (h.sofar.free hb)

end IGBlueprint.Lib.N11_4Shg
