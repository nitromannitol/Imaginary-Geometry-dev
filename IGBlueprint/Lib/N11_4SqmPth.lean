import IGBlueprint.Lib.N11_4SqmDefs

/-! # Node 11.4, the middle of a walk, `SetStepB`: the path

`path_or`: a point of the path of a ready state keeps off the core of the far end, or it lies on the flank, further from the far end than some point outside the
window (an idle walk, which has gone along the flank). `path_far`, `path_off`: so the path lies in the far set and does not meet the piece of the flank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Sqm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Ssa
open IGBlueprint.Lib.N12_2Fin (tip tip_near near_iff level_iff level_near)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {c : Curve} {e : End}

theorem hat_simple (Φ : Strand A) (hc : c.Simple) (hh : c.trace ⊆ closure half) : (hat Φ c).Simple :=
  N7_3Fin.simple_map (N12_2Fin.out_simple hc) ((N12_2Fin.out_trace _ _).trans_subset hh) (zm_cont Φ.b (Φ.h Φ.b)).continuousOn (zm_inj _ _).injOn

theorem hat_trace (Φ : Strand A) (c : Curve) : (hat Φ c).trace = zm Φ.b (Φ.h Φ.b) '' c.trace := by
  rw [← N12_2Fin.out_trace Φ.b c]
  exact N62_6Fin.trace_map' (zm_cont Φ.b (Φ.h Φ.b)).continuousOn

/-- **A path along a simple curve runs in one direction.** -/
theorem along_mono {D : Curve} (Ds : D.Simple) {F : ℝ → Sph} {τ : ℝ} (hτ : τ ∈ I) (cF : ContinuousOn F (Icc τ 1)) (iF : InjOn F (Icc τ 1))
    (h : ∀ v ∈ Icc τ 1, F v ∈ D.trace) : ∃ g : ℝ → ℝ, (∀ v ∈ Icc τ 1, g v ∈ I) ∧ (∀ v ∈ Icc τ 1, D.run (g v) = F v) ∧
      (StrictMonoOn g (Icc τ 1) ∨ StrictAntiOn g (Icc τ 1)) := by
  choose! g gI gr using h
  have Dr := N11_3Fin.run_cont D
  have ig : InjOn g (Icc τ 1) := fun a ha b hb hab => iF ha hb (by rw [← gr a ha, ← gr b hb, hab])
  refine ⟨g, gI, gr, ContinuousOn.strictMonoOn_of_injOn_Icc' hτ.2 ?_ ig⟩
  have emb : IsClosedEmbedding (Set.domRestrict (Icc (0:ℝ) 1) D.run) :=
    (continuousOn_iff_continuous_domRestrict.1 Dr).isClosedEmbedding (injOn_iff_injective.1 Ds)
  rw [continuousOn_iff_continuous_domRestrict]
  let g' : Icc τ 1 → I := fun v => ⟨g v, gI v v.2⟩
  have h1 : Continuous g' := by
    rw [emb.isInducing.continuous_iff]
    have : Set.domRestrict (Icc (0:ℝ) 1) D.run ∘ g' = Set.domRestrict (Icc τ 1) F := funext fun v => gr v v.2
    rw [this]
    exact continuousOn_iff_continuous_domRestrict.1 cF
  exact continuous_subtype_val.comp h1

/-- The first gate of the far end is near this end. -/
theorem V_near (G : Geo Φ) (e : End) : Φ.V e ⊆ e.near (Φ.h e - 6 * Φ.L) := by
  have L0 := G.pos
  by_cases ha : e.activePart Φ.u Φ.i
  · rw [(V_act ha).1]
    intro q hq
    have h1 : zm e (Φ.h e) q ∈ band 0 (Φ.L / 2) := (G.tube e (act_ne ha)).area (image_mono (fun _ h => h.1) (mem_gate.1 hq))
    have h2 : zm e (Φ.h e) q ∈ e.near (-(6 * Φ.L)) := by
      obtain ⟨h3, h4⟩ := h1
      rw [zero_add] at h3
      rw [zero_sub] at h4
      unfold high at h3
      unfold low at h4
      push Not at h3 h4
      refine near_iff.2 (Or.inr ⟨h4.1, h3.1, ?_⟩)
      have a1 := h3.2 h4.1
      have a2 := h4.2 h3.1
      cases e <;> simp only [End.sign] <;> linarith
    exact (zoom_mem_near e (Φ.h e) _ _).1 h2
  · rw [(V_flat ha).1]; exact level_near (by linarith)

theorem core_sub (hL : 0 < Φ.L) (e : End) : core Φ e ⊆ Zn Φ e := N10_9Fin.near_mono (by split_ifs <;> nlinarith)

/-- **Where the path is.** -/
theorem path_or (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) (hs : Stays Φ (hat Φ (flk Φ z.x z.y Φ.s))) {p : Sph} (hp : p ∈ z.P.trace) :
    p ∉ core Φ Φ.b ∨ ¬Boxed Φ.i Φ.b Φ.u ∧ ∃ r ∈ I, ∃ r' ∈ Icc 0 r, (hat Φ (flk Φ z.x z.y Φ.s)).run r = zm Φ.b (Φ.h Φ.b) p ∧
      (hat Φ (flk Φ z.x z.y Φ.s)).run r' ∉ Φ.b.near (-(40 * Φ.L)) := by
  have L0 := G.pos
  set w := way z.u z.m with hw
  have ws := h.way.simple
  have cr := N11_3Fin.run_cont w
  obtain ⟨σ, τ, H⟩ := cut_front G h.way.front
  have near := way_near G B h
  have dj : Disjoint (Zn Φ Φ.a) (Zn Φ Φ.b) := by
    have := G.dj Φ.a; rwa [show oth Φ.a = Φ.b from oth_A _] at this
  have early : ∀ t ∈ Icc 0 τ, w.run t ∉ core Φ Φ.b := fun t ht hc =>
    disjoint_left.1 dj (near (by rw [H.path]; exact (seg_mem cr I0 H.hτ H.hτ.1).2 ⟨t, ht, rfl⟩)) (core_sub L0 _ hc)
  have later := fun v hv => H.later ws rfl h.link.symm (t := v) hv
  -- the launch time
  obtain ⟨tl, htl, el⟩ := way_trace h (launch_mem h)
  have hP : z.P.trace = w.run '' Icc 0 tl := by
    have h1 : z.P = w.part 0 tl := by
      obtain ⟨⟨t', ht', e1⟩, -, e2, -⟩ := N11_4Ssn.thr ws (way_trace h (launch_mem h)) (launch_ne G h)
      have e3 : (w.part 0 t').finish = w.run t' := (seg_ends cr I0 ht').2
      have e4 : t' = tl := ws ht' htl (by rw [el, ← e3, ← e2]; exact congrArg Curve.finish e1)
      exact e1.symm.trans (by rw [e4])
    rw [h1]; exact N15_1.trace_part w le_rfl htl.1 htl.2
  rw [hP] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have tI : t ∈ I := ⟨ht.1, ht.2.trans htl.2⟩
  rcases le_total t τ with h1 | h1
  · exact Or.inl (early t ⟨ht.1, h1⟩)
  have hm := later t ⟨h1, tI.2⟩
  cases hz : z.μ with
  | fresh =>
    refine Or.inl ?_
    have e1 : w.run t = w.run τ := by
      have h2 : z.m.trace = {z.u.1.finish} := by rw [(h.fresh hz).2.1, N7_3Base.curve_trace_const]
      rw [h2, H.fin] at hm; exact hm
    rw [e1]; exact early τ ⟨H.hτ.1, le_rfl⟩
  | launch => exact Or.inl (disjoint_left.1 (h.launch hz).2.2.2.2 hm)
  | idle =>
    obtain ⟨-, nb, hwal, hV, -, hlo, -⟩ := h.idle hz
    refine Or.inr ⟨nb, ?_⟩
    obtain ⟨φ, V, Ln, -⟩ := h.lane
    set D := hat Φ (flk Φ z.x z.y Φ.s) with hD
    have Ds : D.Simple := hat_simple Φ Ln.simple Ln.chord.2.2
    have zc := zm_cont Φ.b (Φ.h Φ.b)
    have m0 : τ ∈ Icc τ 1 := ⟨le_rfl, H.hτ.2⟩
    have m1 : (1 : ℝ) ∈ Icc τ 1 := ⟨H.hτ.2, le_rfl⟩
    have sI : Icc τ 1 ⊆ I := Icc_subset_Icc_left H.hτ.1
    have zn : ∀ (q : Sph) (d : ℝ), zm Φ.b (Φ.h Φ.b) q ∈ Φ.b.near d ↔ q ∈ Φ.b.near (Φ.h Φ.b + d) := fun q d => zoom_mem_near _ _ _ _
    obtain ⟨g, gI, gr, gm⟩ := along_mono Ds (F := fun v => zm Φ.b (Φ.h Φ.b) (w.run v)) H.hτ (zc.comp_continuousOn (cr.mono sI))
      (fun a ha b hb e => ws (sI ha) (sI hb) (zm_inj _ _ e)) fun v hv => by
        rw [hD, hat_trace, ← N11_4Ssn.wal_eq]; exact mem_image_of_mem _ (hwal (later v hv))
    have far0 : D.run (g τ) ∉ Φ.b.near (-(8 * Φ.L)) := fun hc => by
      rw [gr τ m0, zn] at hc
      refine disjoint_left.1 dj (near (by rw [H.path]; exact (seg_mem cr I0 H.hτ H.hτ.1).2 ⟨τ, ⟨H.hτ.1, le_rfl⟩, rfl⟩)) (N10_9Fin.near_mono ?_ hc)
      linarith
    have near1 : D.run (g 1) ∈ Φ.b.near (-(6 * Φ.L)) := by
      rw [gr 1 m1, zn, show w.run 1 = z.m.finish from N11_4Ssn.way_finish h, ← sub_eq_add_neg]
      exact V_near G _ hV
    have anti : StrictAntiOn g (Icc τ 1) := gm.resolve_left fun k =>
      hs (g τ) (gI τ m0) (g 1) (gI 1 m1) (k.monotoneOn m0 m1 H.hτ.2) far0 near1
    have mt : t ∈ Icc τ 1 := ⟨h1, tI.2⟩
    have ml : tl ∈ Icc τ 1 := ⟨h1.trans ht.2, htl.2⟩
    refine ⟨g t, gI t mt, g tl, ⟨(gI tl ml).1, anti.antitoneOn mt ml ht.2⟩, gr t mt, ?_⟩
    rw [gr tl ml, zn, ← sub_eq_add_neg]
    exact fun k => hlo (Or.inr (by rw [← show w.run tl = z.d.launch from el]; exact k))

/-- **The path stays in the levels beyond `6L`.** -/
theorem path_far (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) (hs : Stays Φ (hat Φ (flk Φ z.x z.y Φ.s))) {p : Sph} (hp : p ∈ z.P.trace) :
    zm Φ.b (Φ.h Φ.b) p ∉ Φ.b.near (-(6 * Φ.L)) := by
  have L0 := G.pos
  rcases path_or G B h hs hp with h1 | ⟨-, r, hr, r', hr', e, h2⟩
  · refine fun h3 => h1 (N10_9Fin.near_mono ?_ ((zoom_mem_near Φ.b (Φ.h Φ.b) _ _).1 h3))
    split_ifs <;> linarith
  · rw [← e]
    exact hs r' ⟨hr'.1, hr'.2.trans hr.2⟩ r hr hr'.2 fun h3 => h2 (N10_9Fin.near_mono (by linarith) h3)

/-- **The path does not meet the piece of the flank.** -/
theorem path_off (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) (hs : Stays Φ (hat Φ (flk Φ z.x z.y Φ.s))) {τ : ℝ} (hτ : τ ≤ 1)
    (hn : ∀ r ∈ Ico 0 τ, (hat Φ (flk Φ z.x z.y Φ.s)).run r ∈ Φ.b.near (-((if Boxed Φ.i Φ.b Φ.u then 6 else 8) * Φ.L))) {p : Sph} (hp : p ∈ z.P.trace) :
    ∀ r ∈ Ico 0 τ, (hat Φ (flk Φ z.x z.y Φ.s)).run r ≠ zm Φ.b (Φ.h Φ.b) p := by
  have L0 := G.pos
  intro r hr e
  have h0 := hn r hr
  rcases path_or G B h hs hp with h1 | ⟨nb, q, hq, r', hr', e', h2⟩
  · rw [e] at h0
    refine h1 (N10_9Fin.near_mono ?_ ((zoom_mem_near Φ.b (Φ.h Φ.b) _ _).1 h0))
    split_ifs <;> linarith
  · obtain ⟨φ, V, Ln, -⟩ := h.lane
    have : r = q := hat_simple Φ Ln.simple Ln.chord.2.2 ⟨hr.1, hr.2.le.trans hτ⟩ hq (e.trans e'.symm)
    subst this
    refine h2 (N10_9Fin.near_mono ?_ (hn r' ⟨hr'.1, hr'.2.trans_lt hr.2⟩))
    rw [ite_eq_right nb]; linarith

end IGBlueprint.Lib.N11_4Sqm
