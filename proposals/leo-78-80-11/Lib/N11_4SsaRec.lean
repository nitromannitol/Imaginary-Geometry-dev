import IGBlueprint.Lib.N11_4SsaPth

/-!
# Node 11.4, the middle of a walk: `RecStep`

`Tail`, `tail_of`: the record of the walk is the end piece of the path, from the first gate on. `match_end`: the records near an end `e`.
`path_match`: paths with the same first part whose records match in `Z`, match in `Z`. `near_top`: the key at the top end.
`recStep`: **records which match give the same middle, matching flanks and paths, and the same key**, for both walks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Ssa

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sdc (ordered_refl mat_same mat_piece first_match end_through geo_of)
open IGBlueprint.Lib.N12_2Fin (tip tip_near)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x x' y y' m m' : Curve} {u : Curve × Curve} {Dm R S : ℝ} {Z : Set Sph}

/-- The path `c` up to `σ`, and the record of the walk after it. -/
structure Tail (u : Curve × Curve) (m c : Curve) (σ : ℝ) : Prop where
  mem : σ ∈ I
  lt : σ < 1
  head : u.2 = seg c.run 0 σ
  tail : u.1.join m = seg c.run σ 1

theorem tail_of (G : Geo Φ) (o : Over Φ y u m) : ∃ σ, Tail u m (way u m) σ := by
  obtain ⟨hs, M, hf, ha⟩ := o
  have cr := N11_3Fin.run_cont (way u m)
  obtain ⟨σ, τ, H⟩ := cut_front G hf
  obtain ⟨β, hβ, e⟩ := H.arc
  have hβI := mem_I H.hτ I1 hβ
  have hσI := mem_I I0 H.hτ H.hσ
  have sm := M.simple
  rw [e] at sm
  have em : m = seg (way u m).run τ β := ha.symm.trans e
  have lt : τ < β := lt_of_le_of_ne hβ.1 fun h => by
    rw [← h] at sm
    exact zero_ne_one (sm I0 I1 ((seg_ends cr H.hτ H.hτ).1.trans (seg_ends cr H.hτ H.hτ).2.symm))
  have ms : m.start = (way u m).run τ := (congrArg Curve.start em).trans (seg_ends cr H.hτ hβI).1
  have mf : m.finish = (way u m).run β := (congrArg Curve.finish em).trans (seg_ends cr H.hτ hβI).2
  have b1 : β = 1 := by
    have h1 : (way u m).finish = m.finish := N1_1.join_finish _ _ (H.fin'.trans ms.symm)
    exact (hs I1 hβI (h1.trans mf)).symm
  refine ⟨σ, hσI, H.hσ.2.trans_lt (lt.trans_eq b1), H.snd, ?_⟩
  have h2 : u.1.join m = (seg (way u m).run σ τ).join (seg (way u m).run τ β) := congrArg₂ Curve.join H.fst em
  rw [h2, seg_join' cr hσI hβI ⟨H.hσ.2, hβ.1⟩, b1]

theorem Tail.simple {c : Curve} {σ : ℝ} (hc : c.Simple) (T : Tail u m c σ) : (u.1.join m).Simple := by
  rw [T.tail]; exact simple_part hc (N11_3Fin.run_cont c) T.mem I1 T.lt

/-- **Paths with the same first part whose records match, match.** -/
theorem path_match {c c' : Curve} {σ σ' : ℝ} (hc : c.Simple) (hc' : c'.Simple) (T : Tail u m c σ) (T' : Tail u m' c' σ')
    (h : OrderedMatch Z (u.1.join m) (u.1.join m')) : OrderedMatch Z c c' := by
  rw [T.tail, T'.tail] at h
  exact ((mat_same hc hc' I0 T.mem I0 T'.mem T.mem.1 T'.mem.1 (T.head.symm.trans T'.head)).glue T.mem.1 T.lt.le
    (mat_piece hc hc' T.mem I1 T'.mem I1 T.lt T'.lt h)).ordered

/-- The records of the first walk and of the walk match near both ends. -/
theorem match_end (h1 : (u.1.join m).Simple) (h2 : (u.1.join m').Simple)
    (hm : Φ.Match S (Φ.view x y).1 (Φ.view x' y').1 (u.1.join m) (u.1.join m')) (e : End) :
    (Φ.i = false → OrderedMatch (e.near (Φ.h e - S)) (Φ.seen y).1 (Φ.seen y').1) ∧
      OrderedMatch (e.near (Φ.h e - S)) (u.1.join m) (u.1.join m') := by
  obtain ⟨-, z, t, hz, h⟩ := hm
  have g := (hz e).1
  cases hi : Φ.i
  · rw [hi] at h
    obtain ⟨k1, k2, k3, k4⟩ : (Φ.seen y).1 = (WalkSide Φ.s z.1).1 ∧ u.1.join m = (WalkSide Φ.s z.1).2 ∧
      (Φ.seen y').1 = (WalkSide Φ.s t.1).1 ∧ u.1.join m' = (WalkSide Φ.s t.1).2 := h
    refine ⟨fun _ => ?_, ?_⟩
    · rw [k1, k3]; exact g Φ.s true
    · have g2 : OrderedMatch (e.near (Φ.h e - S)) (WalkSide Φ.s z.1).2.rev (WalkSide Φ.s t.1).2.rev := g Φ.s false
      rw [← k2, ← k4] at g2
      have g3 := orderedMatch_rev (N14_1.simple_rev h1) (N14_1.simple_rev h2) g2
      rwa [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at g3
  · rw [hi] at h
    obtain ⟨-, k2, k4⟩ : (Φ.seen y).1 = (Φ.seen y').1 ∧ u.1.join m = (WalkSide Φ.s z.1).1 ∧ u.1.join m' = (WalkSide Φ.s t.1).1 := h
    refine ⟨fun h => absurd h (by decide), ?_⟩
    rw [k2, k4]; exact g Φ.s true

/-- Flanks which match near the top have the same piece there. -/
theorem near_top {J : Junction} (hb : J.e = .top) {h r : ℝ} (hr : r < h - 20 * J.L) {c c' : Curve} (sc : c.Simple) (sc' : c'.Simple)
    (hc : halfChord c) (hc' : halfChord c') (hm : OrderedMatch (End.top.near r) c c') : J.nearArc h c = J.nearArc h c' := by
  have e : ∀ c : Curve, J.nearArc h c = (zoomEnd .top h c.rev).through (extendedLevel .top (-(20 * J.L))) := fun c => by
    unfold Junction.nearArc
    rw [hb, N11_4Sdj.zoom_rev]; rfl
  have hi : ∀ c : Curve, halfChord c → dilation (Real.exp (-(End.top.sign * h))) (c.rev.run 0) ∈ End.top.near (-(20 * J.L)) := fun c hc => by
    rw [N11_4Sdc.rev_run0, hc.2.1, N6_5.dilation_pole]
    exact tip_near .top _
  have lo : ∀ c : Curve, halfChord c → dilation (Real.exp (-(End.top.sign * h))) (c.rev.run 1) ∈ (oth .top).near (-(-(20 * J.L))) :=
    fun c hc => by
      rw [N11_4Sdc.rev_run1, hc.1, N6_5.dilation_pt, mul_zero]
      exact tip_near .bottom _
  rw [e, e]
  exact end_through (r := r) (by linarith) (orderedMatch_rev sc sc' hm) (hi c hc) (hi c' hc') (lo c hc) (lo c' hc')

/-- **The records at one strand.** -/
theorem rec_core (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm) (hD : 80 * Φ.L ≤ Dm) (hR : 0 ≤ R)
    (a : Around Φ x y) (a' : Around Φ x' y') (o : Over Φ y u m) (o' : Over Φ y' u m') (he : (Φ.view x y).2 = (Φ.view x' y').2)
    (hm : Φ.Match (R + 21 * Φ.L) (Φ.view x y).1 (Φ.view x' y').1 (u.1.join m) (u.1.join m')) :
    x = x' ∧ (∀ e : End, OrderedMatch (e.near (Φ.h e - R)) (flk Φ x y Φ.s) (flk Φ x' y' Φ.s) ∧
      OrderedMatch (e.near (Φ.h e - R)) (way u m) (way u m')) ∧
    (∀ t, Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (flk Φ x y t) = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (flk Φ x' y' t)) ∧
    ∀ t, Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ x y t) = Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ x' y' t) := by
  have L0 := G.pos
  have dD := ok.deep
  have hx : x = x' := by
    have r := N11_4.restore_middle G.pos G.val Φ.C (by linarith : 40 * Φ.L < Φ.D) false
    have h2 : Φ.C.missing Φ.L Φ.D false x = Φ.C.missing Φ.L Φ.D false x' := congrArg Prod.fst he
    have h3 : Φ.C.middle Φ.L Φ.D false x = Φ.C.middle Φ.L Φ.D false x' := hm.1
    rw [← r x a.mid, ← r x' a'.mid, h2, h3]
  obtain ⟨σ, T⟩ := tail_of G o
  obtain ⟨σ', T'⟩ := tail_of G o'
  have g := match_end (T.simple o.1) (T'.simple o'.1) hm
  have mono : ∀ e : End, e.near (Φ.h e - R) ⊆ e.near (Φ.h e - (R + 21 * Φ.L)) := fun e => N10_9Fin.near_mono (by linarith)
  have fy : Φ.i = false → ∀ e : End, OrderedMatch (e.near (Φ.h e - (R + 21 * Φ.L))) y y' := fun hi e => by
    have e0 : ∀ y, Φ.seen y = read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y := fun y => by unfold Strand.seen; rw [hi]; rfl
    have h1 := (g e).1 hi
    have h2 : (Φ.seen y).2 = (Φ.seen y').2 := (Prod.mk.inj he).2
    rw [e0, e0] at h1 h2
    exact first_match G (a.first hi) (a'.first hi) h2 h1
  have key : ∀ t, flk Φ x y t = flk Φ x' y' t ∨ Φ.i = false ∧ flk Φ x y t = y ∧ flk Φ x' y' t = y' := fun t => by
    unfold flk
    by_cases h : t = Φ.s
    · cases hi : Φ.i
      · right; simp [h]
      · left; simp [h]
    · left; simp [h, hx]
  refine ⟨hx, fun e => ⟨?_, N11_4Rdd2.ordered_anti (mono e) (path_match o.1 o'.1 T T' (g e).2)⟩, fun t => ?_, fun t => ?_⟩
  · rcases key Φ.s with h | ⟨h, h1, h2⟩
    · rw [h]; exact ordered_refl _ _
    · rw [h1, h2]; exact N11_4Rdd2.ordered_anti (mono e) (fy h e)
  · rcases key t with h | ⟨h, h1, h2⟩
    · rw [h]
    · have ea : Φ.a = .top := by unfold Strand.a; rw [h]; rfl
      obtain ⟨s1, s2, -⟩ := (firstTest_iff y).1 (a.first h)
      obtain ⟨s1', s2', -⟩ := (firstTest_iff y').1 (a'.first h)
      have eh : Φ.J₀.deep Φ.D₀ = Φ.h .top := ea ▸ ok.tied₀.deep.symm
      rw [h1, h2, eh]
      exact near_top (B₀.at_.trans ea) (by rw [B₀.len]; linarith) s1 s1' s2 s2' (fy h .top)
  · rcases key t with h | ⟨h, h1, h2⟩
    · rw [h]
    · have eb : Φ.b = .bottom := by unfold Strand.b; rw [h]; rfl
      have eh : Φ.J₁.deep Φ.D₁ = Φ.h .bottom := eb ▸ ok.tied₁.deep.symm
      rw [h1, h2, eh]
      exact N11_4Rdp.nearArc_match (B₁.at_.trans eb) (by rw [B₁.len]; linarith)
        ((firstTest_iff y).1 (a.first h)).2.1 ((firstTest_iff y').1 (a'.first h)).2.1 (fy h .bottom)

theorem recStep_of {Adm : Profile → ℝ → Scheme → Prop} (hv : ∀ p L A, Adm p L A → ∀ e, (A e).valid p e L) (i : Bool) (k : ℝ) (p : Profile) :
    N11_4Ssn.RecStep Adm i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL A hA J₀ J₁ h₀ h₁ s
  refine ⟨80 * L, 21 * L, by linarith, ?_⟩
  intro C D D₀ D₁ Φ ok R hR _ x x' y y' u m m' a a' o o' _ _ he hm
  exact rec_core (geo_of (Φ := Φ) (hv p L A hA) h₀ h₁ le_rfl ok) h₀ h₁ ok le_rfl hR a a' o o' he hm

/-- **`RecStep`** for the labels of the scheme. -/
theorem recStep (i : Bool) (k : ℝ) (p : Profile) : N11_4Ssn.RecStep N11_4Gek.AdmUsedK i k p := recStep_of (fun _ _ _ h => h.used.1.redraw.1) i k p

end IGBlueprint.Lib.N11_4Ssa
