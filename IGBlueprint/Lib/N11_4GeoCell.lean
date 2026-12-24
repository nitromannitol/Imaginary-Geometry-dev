import IGBlueprint.Lib.N11_4GeoMember
import IGBlueprint.Lib.N11_4GeoArcSets
import IGBlueprint.Lib.N11_4Model
import IGBlueprint.Lib.N11_4GeoTubes

/-!
# Node 11.4: the central arcs round one chord

Round one model chord all chords of a compact family have the same box and the same two tubes.  The arcs
of those chords from `v` to the level `20L` form a compact family, and every member of it stays in its
window, leaves the box straight on and misses the discs of both tubes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Ce
open IGBlueprint IGBlueprint.Lib
open N11_4Md N11_4Ar
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- The turned path of `d` between the times `a` and `b`. -/
def middle (e : End) (d : Curve) (a b : ℝ) : Curve :=
  Curve.ofFun fun x => e.turn (d.run (a + (b - a) * x))

/-- An outward curve whose turned path between `a` and `b` lies in the cell of `μ`, and which is beyond
the levels `30L` outside these times. -/
structure Fit (e : End) (L η : ℝ) (μ d : Curve) (a b : ℝ) : Prop where
  simple : d.Simple
  a0 : 0 ≤ a
  ab : a < b
  b1 : b ≤ 1
  near : dist (middle e d a b) μ < η
  out : Outside e L a b d

/-- What a chord has for its model to be a member of the family in the cell of `μ`. -/
structure Member (e : End) (L η : ℝ) (μ c : Curve) : Prop where
  simple : c.Simple
  near : dist (model e c) μ < η
  first : low (-(30 * L)) ((model e c).run 0)
  last : high (30 * L) ((model e c).run 1)
  ret4 : noReturn (-(4 * L)) (L / 10) (model e c)
  ret7 : noReturn (7 * L) (L / 10) (model e c)

theorem middle_whole (e : End) (d : Curve) : middle e d 0 1 = d.map e.turn := by
  change _ = Curve.ofFun (fun x => e.turn (d.run x))
  refine N5_2.ofFun_congr fun x _ => ?_
  rw [sub_zero, one_mul, zero_add]

theorem simple_outward (e : End) {c : Curve} (hc : c.Simple) : (e.outward c).Simple := by
  have hG : ContinuousOn (fun x => c.run (flip e x)) I := run_flip_cont e c
  have hi : InjOn (fun x => c.run (flip e x)) I := fun x hx y hy h =>
    flip_inj e (hc (flip_maps e hx) (flip_maps e hy) h)
  obtain ⟨θ, θm, -, θI, -, -, -, θr⟩ := run_ofFun_inj hG hi
  rw [outward_eq]
  intro x hx y hy h
  rw [θr x hx, θr y hy] at h
  exact θm.injOn hx hy (hi (θI hx) (θI hy) h)

/-- A chord of the family is itself in the cell, outward. -/
theorem fit_of_member {e : End} {L η : ℝ} {μ c : Curve} (hc : Member e L η μ c) :
    Fit e L η μ (e.outward c) 0 1 := by
  have hends : ((e.outward c).map e.turn).start = e.turn (e.outward c).start ∧
      ((e.outward c).map e.turn).finish = e.turn (e.outward c).finish :=
    N11_3Fin.ends_ofFun ((turn_cont e).comp_continuousOn (N11_3Fin.run_cont _))
  refine ⟨simple_outward e hc.simple, le_rfl, one_pos, le_rfl, ?_, ?_, ?_⟩
  · rw [middle_whole]; exact hc.near
  · intro t ht
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    have h : (model e c).run 0 = e.turn ((e.outward c).run 0) := hends.1
    exact h ▸ hc.first
  · intro t ht
    obtain rfl : t = 1 := le_antisymm ht.2 ht.1
    have h : (model e c).run 1 = e.turn ((e.outward c).run 1) := hends.2
    exact h ▸ hc.last

/-- The arcs of the models of a family, from `v` to the level `20L`, in physical coordinates. -/
def arcs (e : End) (H : ℂ ≃ₜ ℂ) (L : ℝ) (Λ : Set Curve) : Set Curve :=
  (fun y : Curve => y.map e.turn) ''
    (N11_4As.parts Λ ∩ ({y | y.start ∈ e.turn ⁻¹' (box e H).v} ∩
      {y | y.finish ∈ {q | ¬ low (20 * L) q ∧ ¬ high (20 * L) q}} ∩
      {y | y.trace ⊆ {q | ¬ high (20 * L) q}}))

theorem isCompact_line (B : EndBox) (hB : Continuous B.F) (x : ℝ) : IsCompact (B.line x) := by
  refine IsCompact.image ?_ hB
  exact frame_compact.inter_right (isClosed_eq Complex.continuous_re continuous_const)

theorem isCompact_arcsOf (e : End) (H : ℂ ≃ₜ ℂ) (L : ℝ) {Λ : Set Curve} (hΛ : IsCompact Λ) :
    IsCompact (arcs e H L Λ) := by
  have hhigh : IsClosed {q : Sph | ¬ high (20 * L) q} := (N14_1.isOpen_high _).isClosed_compl
  have hlow : IsClosed {q : Sph | ¬ low (20 * L) q} := (N14_1.isOpen_low _).isClosed_compl
  exact N11_4As.isCompact_arcs hΛ
    ((isCompact_line (box e H) (box_cont e H) 0).isClosed.preimage (turn_cont e))
    (hlow.inter hhigh) hhigh (turn_cont e)

theorem ends_map (c : Curve) {g : SphereMap} (hg : Continuous g) :
    (c.map g).start = g c.start ∧ (c.map g).finish = g c.finish :=
  N11_3Fin.ends_ofFun (hg.comp_continuousOn (N11_3Fin.run_cont c))

theorem turn_image (e : End) (y : Curve) : (y.map e.turn).trace = e.turn '' y.trace :=
  N30_2Trace.trace_map y (turn_cont e)

/-- A part of a curve from `v` to the level `20L` belongs to the arcs of every family which has its
turned path. -/
theorem mem_arcs {e : End} {H : ℂ ≃ₜ ℂ} {L : ℝ} {d : Curve} (hds : d.Simple) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) {Λ : Set Curve} (hm : middle e d a b ∈ Λ) {α β : ℝ} (hα : a ≤ α)
    (hαβ : α < β) (hβ : β ≤ b) (hv : d.run α ∈ (box e H).v)
    (hlow : ∀ s ∈ Ico α β, low (20 * L) (e.turn (d.run s)))
    (hend : ¬ low (20 * L) (e.turn (d.run β))) :
    d.part α β ∈ arcs e H L Λ := by
  obtain ⟨α', hα', β', hβ', h', heq⟩ := N11_4Me.part_of_model hds e ha0 hb1 hα hαβ hβ
  change d.part α β = ((middle e d a b).part α' β').map e.turn at heq
  set y := (middle e d a b).part α' β' with hy
  refine ⟨y, ⟨⟨_, hm, α', hα', β', hβ', h'.le, rfl⟩, ?_⟩, heq.symm⟩
  have hx : d.part α β = y.map e.turn := heq
  have hαI : α ∈ I := ⟨ha0.trans hα, hαβ.le.trans (hβ.trans hb1)⟩
  have hβI : β ∈ I := ⟨(ha0.trans hα).trans hαβ.le, hβ.trans hb1⟩
  have hends := N11_3Fin.seg_ends (N11_3Fin.run_cont d) hαI hβI
  have hye := ends_map y (turn_cont e)
  have hs : e.turn y.start = d.run α := by rw [← hye.1, ← hx]; exact hends.1
  have hf : e.turn y.finish = d.run β := by rw [← hye.2, ← hx]; exact hends.2
  have hnh : ¬ high (20 * L) (e.turn (d.run β)) := by
    have hcl : IsClosed {q : Sph | ¬ high (20 * L) q} := (N14_1.isOpen_high _).isClosed_compl
    have hmaps : MapsTo (fun s => e.turn (d.run s)) (Ico α β) {q | ¬ high (20 * L) q} :=
      fun s hs h => N11_4Ar.not_low_high (p := e.turn (d.run s)) (a := 20 * L) le_rfl
        (by rw [add_zero]; exact h) (by rw [sub_zero]; exact hlow s hs)
    have hcont : ContinuousOn (fun s => e.turn (d.run s)) (closure (Ico α β)) := by
      rw [closure_Ico hαβ.ne]
      exact ((turn_cont e).comp_continuousOn (N11_3Fin.run_cont d)).mono
        (Icc_subset_Icc hαI.1 hβI.2)
    have h := hmaps.closure_of_continuousOn hcont
    rw [closure_Ico hαβ.ne, hcl.closure_eq] at h
    exact h (right_mem_Icc.2 hαβ.le)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change e.turn y.start ∈ (box e H).v
    rw [hs]; exact hv
  · change ¬ low (20 * L) y.finish
    rw [← turn_turn e y.finish, hf]; exact hend
  · change ¬ high (20 * L) y.finish
    rw [← turn_turn e y.finish, hf]; exact hnh
  · intro q hq
    have h1 : e.turn q ∈ (d.part α β).trace := by
      rw [hx, turn_image]; exact mem_image_of_mem _ hq
    have htr := N15_1.trace_part d hαI.1 hαβ.le hβI.2
    rw [htr] at h1
    obtain ⟨s, hs, hsq⟩ := h1
    have hq' : q = e.turn (d.run s) := by rw [hsq, turn_turn]
    change ¬ high (20 * L) q
    rw [hq']
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; exact hnh
    · exact fun hh => N11_4Ar.not_low_high (p := e.turn (d.run s)) (a := 20 * L) le_rfl
        (by rw [add_zero]; exact hh) (by rw [sub_zero]; exact hlow s ⟨hs.1, h⟩)

/-- Far times of a simple chord are uniformly far apart. -/
theorem gap {μ : Curve} (hμ : μ.Simple) {s t : ℝ} (hst : s < t) :
    ∃ g > 0, ∀ x ∈ Icc 0 s, ∀ y ∈ Icc t 1, g ≤ sdist (μ.run x) (μ.run y) := by
  have hc : ContinuousOn μ.run I := N11_3Fin.run_cont μ
  rcases lt_or_ge s 0 with h0 | h0
  · exact ⟨1, one_pos, fun x hx => absurd (hx.1.trans hx.2) (not_le.2 h0)⟩
  rcases lt_or_ge 1 t with h1 | h1
  · exact ⟨1, one_pos, fun _ _ y hy => absurd (hy.1.trans hy.2) (not_le.2 h1)⟩
  have hA : Icc 0 s ⊆ I := Icc_subset_Icc le_rfl (hst.le.trans h1)
  have hB : Icc t 1 ⊆ I := Icc_subset_Icc (h0.trans hst.le) le_rfl
  have hK : IsCompact (μ.run '' Icc 0 s) := isCompact_Icc.image_of_continuousOn (hc.mono hA)
  have hK' : IsCompact (μ.run '' Icc t 1) := isCompact_Icc.image_of_continuousOn (hc.mono hB)
  have hd : Disjoint (μ.run '' Icc 0 s) (μ.run '' Icc t 1) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have := hμ (hB hy) (hA hx) e
    linarith [hx.2, hy.1]
  obtain ⟨δ, hδ, h⟩ := hd.exists_thickenings hK hK'.isClosed
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  by_contra hh
  rw [not_le] at hh
  have hxy : dist (μ.run x) (μ.run y) < δ := (CurveBorel.dist_le_sdist _ _).trans_lt hh
  exact Set.disjoint_left.1 h (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hx, by
    rwa [dist_comm]⟩) (self_subset_thickening hδ _ (mem_image_of_mem _ hy))

theorem closure_disc {p q : Sph} {r : ℝ} (h : q ∈ closure (N11_4D.disc p r)) : sdist p q ≤ r := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨q', hq', hd⟩ := Metric.mem_closure_iff.1 h (ε / Real.pi) (div_pos hε Real.pi_pos)
  have h1 : sdist q' q ≤ Real.pi / 2 * (ε / Real.pi) := by
    refine (CurveBorel.sdist_le_dist _ _).trans ?_
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_left hd.le (by positivity)
  have h2 : Real.pi / 2 * (ε / Real.pi) < ε := by
    have h3 : Real.pi / 2 * (ε / Real.pi) = ε / 2 := by
      field_simp
    rw [h3]
    exact half_lt_self hε
  have h4 := CurveBorel.sdist_triangle p q' q
  change sdist p q' < r at hq'
  linarith

/-- The cell of one model chord. -/
theorem cell {μ : Curve} (hμ : μ.Simple) {H : ℂ ≃ₜ ℂ} {σ : ℝ → ℝ} (hC : Charted μ H σ) (e : End)
    {L : ℝ} (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0)
    (hbelow : ∀ z ∈ closedBall (0 : ℂ) 10, level (pt (H z)) < -(L / 10))
    (h30 : low (-(30 * L)) (μ.run 0)) (hret : noReturn 0 (L / 10) μ)
    (hdeep : noReturn (-(20 * L)) (L / 10) μ)
    {n1 n2 : ℝ} (h1 : 1 ≤ n1) (h12 : n1 + 2 ≤ n2) (h2 : n2 ≤ 19) {r : ℝ} (hr : 0 < r) :
    ∃ (p : ℕ → ℝ) (ρ : ℝ) (M K : ℕ), 0 < ρ ∧ ρ ≤ r ∧ M ≤ K ∧
      (∀ i ≤ K, p i ∈ Icc 0 (σ (-(3 / 2)))) ∧ (∀ i ≤ K, high (-(21 * L)) (μ.run (p i))) ∧
      (∀ i < K, N11_4D.disc (e.turn (μ.run (p i))) ρ ⊆
        e.near (-L) ∩ ((box e H).F '' rearSet)ᶜ) ∧
      (∀ c, (tubeOf e H μ p ρ L n2 K).follows c → (tubeOf e H μ p ρ L n1 M).follows c) ∧
      Ordered L n1 μ p ρ M K ∧
      ∃ η > 0,
        (∀ (d : Curve) (a b : ℝ), Fit e L η μ d a b →
          N11_4P.Passing (box e H) d ∧
          (tubeOf e H μ p ρ L n1 M).follows ((box e H).toV d).rev ∧
          (tubeOf e H μ p ρ L n2 K).follows ((box e H).toV d).rev ∧
          ∃ α ∈ I, a < α ∧ α < b ∧ (box e H).toV d = N11_3Fin.seg d.run 0 α ∧
            d.run α ∈ (box e H).v ∧ high (-(39 / 10 * L)) (e.turn (d.run α))) ∧
        ∀ Λ : Set Curve, (∀ m ∈ Λ, ∃ c, m = model e c ∧ Member e L η μ c) → ∀ x ∈ arcs e H L Λ,
          (∃ c α β, Member e L η μ c ∧ model e c ∈ Λ ∧ 0 < α ∧ α < β ∧ β < 1 ∧
            x = (e.outward c).part α β) ∧
          x.Simple ∧
          (Disjoint x.trace (closure (e.near (5 * L))) ∧
            ∀ u ∈ I, ∀ v ∈ I, u ≤ v → x.run u ∉ e.near (-(8 * L)) →
              x.run v ∉ e.near (-(6 * L))) ∧
          ((∃ u ∈ I, x.run u ∈ (box e H).line 4 ∧
              ∀ v ∈ Icc 0 u, x.run v ∈ (box e H).F '' {z ∈ EndBox.frame | |z.im| < 1}) ∧
            ∀ u ∈ I, ∀ v ∈ I, u ≤ v → x.run u ∈ (box e H).line (9 / 4) →
              x.run v ∉ (box e H).F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2}) ∧
          ∀ k, 1 ≤ k →
            (k + 1 < (tubeOf e H μ p ρ L n1 M).n →
              Disjoint (closure ((tubeOf e H μ p ρ L n1 M).patch k)) x.trace) ∧
            (k + 1 < (tubeOf e H μ p ρ L n2 K).n →
              Disjoint (closure ((tubeOf e H μ p ρ L n2 K).patch k)) x.trace) := by
  have hσ : σ (-(3 / 2)) < σ (-(1 / 2)) := hC.mono (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num)
  obtain ⟨g, hg, hgap⟩ := gap hμ hσ
  obtain ⟨p, ρ, M, K, hρ, hρr, hMK, hp, hph, hdisc, hfol, hord, η1, hη1, H1⟩ :=
    exists_tubes_held hC e hL hlev hbelow h30 hret hdeep h1 h12 h2 (lt_min hr (show 0 < g / 4 by positivity))
  obtain ⟨η2, hη2, H2⟩ := follows_of_shadow hC e hL hlev
  obtain ⟨η3, hη3, H3⟩ := passing_of_shadow hC e hL hlev
  set η := min (min η1 η2) (min η3 (g / 4)) with hη
  have hη0 : 0 < η := lt_min (lt_min hη1 hη2) (lt_min hη3 (by positivity))
  have le1 : η ≤ η1 := (min_le_left _ _).trans (min_le_left _ _)
  have le2 : η ≤ η2 := (min_le_left _ _).trans (min_le_right _ _)
  have le3 : η ≤ η3 := (min_le_right _ _).trans (min_le_left _ _)
  have le4 : η ≤ g / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- the clock of a curve of the cell
  have clock : ∀ (d : Curve) (a b : ℝ), Fit e L η μ d a b → ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧
      ContinuousOn φ I ∧ φ 0 = a ∧ φ 1 = b ∧
      ∀ y ∈ I, sdist (e.turn (d.run (φ y))) (μ.run y) < η := fun d a b h =>
    N11_4Ar.clock_member (e := e) (μ := μ) h.simple h.a0 h.ab h.b1 h.near
  refine ⟨p, ρ, M, K, hρ, hρr.trans (min_le_left _ _), hMK, hp, hph, hdisc, hfol, hord, η, hη0, ?_, ?_⟩
  · intro d a b hF
    obtain ⟨φ, f1, f2, f3, f4, f5⟩ := clock d a b hF
    obtain ⟨g1, g2, g3⟩ := H1 d a b φ hF.simple hF.a0 hF.b1 f1 f2 f3 f4
      (fun y hy => (f5 y hy).trans_le le1) hF.out
    obtain ⟨-, x, hx, hα, hα0, hseg, hv⟩ := H3 d a b φ hF.simple hF.a0 hF.b1 f1 f2 f3 f4
      (fun y hy => (f5 y hy).trans_le le3) hF.out
    obtain ⟨z, hz, ez⟩ := hv
    have hzl := hlev z (frame_ball hz.1)
    have hzlev := abs_lt.1 hzl.1
    have hturn : e.turn (d.run (φ (σ x))) = pt (H z) := by rw [← ez, box_F, turn_turn]
    refine ⟨g1, g2, g3, φ (σ x), hα, ?_, ?_, hseg, ⟨z, hz, ez⟩, ?_⟩
    · refine lt_of_not_ge fun h => ?_
      have h' := hF.out.1 _ ⟨hα.1, h⟩
      rw [hturn] at h'
      rcases h' with h' | ⟨-, h'⟩
      · exact hzl.2 h'
      · linarith [hzlev.1]
    · refine lt_of_not_ge fun h => ?_
      have h' := hF.out.2 _ ⟨h, hα.2⟩
      rw [hturn] at h'
      rcases h' with h' | ⟨-, h'⟩
      · exact OnePoint.coe_ne_infty _ h'
      · linarith [hzlev.2]
    · rw [hturn]
      exact Or.inr ⟨hzl.2, by linarith [hzlev.1]⟩
  · intro Λ hΛ x hx
    obtain ⟨y, ⟨⟨m, hm, a, ha, b, hb, hab, rfl⟩, ⟨⟨hys, hyf1, hyf2⟩, hyt⟩⟩, rfl⟩ := hx
    obtain ⟨c, rfl, hc⟩ := hΛ m hm
    set d := e.outward c with hd
    have hds : d.Simple := simple_outward e hc.simple
    set y := (model e c).part a b with hy
    have hye := ends_map y (turn_cont e)
    have hxs : e.turn y.start ∈ (box e H).v := hys
    obtain ⟨z, hz, ez⟩ := hxs
    have hzp : y.start = pt (H z) := by
      refine turn_inj e ?_
      rw [← ez, box_F]
    have hzl := hlev z (frame_ball hz.1)
    have hzlev := abs_lt.1 hzl.1
    have hzpole : pt (H z) ≠ pole := OnePoint.coe_ne_infty _
    have hlow20 : low (20 * L) y.start := by
      rw [hzp]
      exact Or.inr ⟨hzpole, by linarith [hzlev.2]⟩
    have hhigh : high (-(39 / 10 * L)) y.start := by
      rw [hzp]
      exact Or.inr ⟨hzl.2, by linarith [hzlev.1]⟩
    have hnlow30 : ¬ low (-(30 * L)) y.start := by
      rw [hzp]
      rintro (h | ⟨-, h⟩)
      · exact hzl.2 h
      · linarith [hzlev.1]
    -- `a < b`, since the two ends have different levels
    have hab' : a < b := by
      refine lt_of_le_of_ne hab fun h => ?_
      have hseg := N11_3Fin.seg_ends (N11_3Fin.run_cont (model e c)) ha hb
      have hsf : y.start = y.finish := by
        change (N11_3Fin.seg (model e c).run a b).start =
          (N11_3Fin.seg (model e c).run a b).finish
        rw [hseg.1, hseg.2, h]
      exact hyf1 (hsf ▸ hlow20)
    obtain ⟨α, hα, β, hβ, hαβ, hpart, hra, hrb⟩ := N11_4Me.arc_of_model hds e ha hb hab'
    change y.map e.turn = d.part α β at hpart
    have hsegm := N11_3Fin.seg_ends (N11_3Fin.run_cont (model e c)) ha hb
    have hstart : y.start = e.turn (d.run α) := hsegm.1.trans hra
    have hfin : y.finish = e.turn (d.run β) := hsegm.2.trans hrb
    have hα0 : 0 < α := by
      refine lt_of_le_of_ne hα.1 fun h => ?_
      apply hnlow30
      have h0 : (model e c).run 0 = e.turn (d.run 0) := (ends_map d (turn_cont e)).1
      rw [hstart, ← h, ← h0]
      exact hc.first
    have hβ1 : β < 1 := by
      refine lt_of_le_of_ne hβ.2 fun h => hyf2 ?_
      have h1 : (model e c).run 1 = e.turn (d.run 1) := (ends_map d (turn_cont e)).2
      rw [hfin, h, ← h1]
      rcases hc.last with h' | ⟨h0, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h0, by linarith⟩
    have hsimple : (d.part α β).Simple := by
      obtain ⟨θ, θm, θI, -, θr⟩ := N11_4Me.run_part hds hα hβ hαβ
      intro u hu v hv h
      rw [θr u hu, θr v hv] at h
      have h' := hds (N11_4Me.seg_mem hα hβ hαβ.le (θI hu)).2
        (N11_4Me.seg_mem hα hβ hαβ.le (θI hv)).2 h
      exact θm.injOn hu hv (mul_left_cancel₀ (sub_pos.2 hαβ).ne' (add_left_cancel h'))
    have hstage := N11_4Me.staged hds e hα hβ hαβ hL hc.ret4 hc.ret7 (hstart ▸ hhigh)
    have hF := fit_of_member hc
    obtain ⟨φ, f1, f2, f3, f4, f5⟩ := clock d 0 1 hF
    obtain ⟨t1, t2, t3, t4, t5⟩ := H2 d 0 1 φ le_rfl le_rfl f1 f2 f3 f4
      (fun y hy => (f5 y hy).trans_le le2) hF.out
    have hvα : d.run α = (box e H).F z := by
      rw [box_F, ← hzp, hstart, turn_turn]
    have hz8 : z ∈ closedBall (0 : ℂ) 8 := N11_4P.mem_frame_norm hz.1
    obtain ⟨x0, hx0, hαx0, hzx⟩ := t5 α hα z hz8 hvα
    have hx0' : x0 ∈ Icc (-(1 / 10) : ℝ) (1 / 10) := by
      have h := (Complex.abs_re_le_norm (z - x0)).trans hzx.le
      rw [Complex.sub_re, Complex.ofReal_re, hz.2, zero_sub, abs_neg, abs_le] at h
      exact h
    have hstr := N11_4Me.straight hds e H (τ := φ ∘ σ) (α := α) (β := β) (x0 := x0) (L := L)
      t1 t2 t3 t4 t5 hx0' hαx0 hβ hαβ hL hlev (hfin ▸ hyf1)
    -- the far times of the arc are far times of the model
    have hfar : ∀ q ∈ (d.part α β).trace, ∃ w ∈ Icc (σ (-(1 / 2))) 1,
        sdist (e.turn q) (μ.run w) < η := by
      intro q hq
      obtain ⟨s, hs, rfl⟩ := (N11_4Me.mem_trace_part hds hα hβ hαβ).1 hq
      have hsI : s ∈ I := ⟨hα.1.trans hs.1, hs.2.trans hβ.2⟩
      obtain ⟨w, hw, hws⟩ : s ∈ φ '' Icc 0 1 :=
        intermediate_value_Icc zero_le_one f2 (by rw [f3, f4]; exact hsI)
      refine ⟨w, ⟨?_, hw.2⟩, hws ▸ f5 w hw⟩
      have hx9 : x0 ∈ Icc (-10 : ℝ) 10 := ⟨by linarith [hx0'.1], by linarith [hx0'.2]⟩
      have hσx : σ x0 ∈ I := Ioo_subset_Icc_self (hC.maps hx9)
      have h1 : σ (-(1 / 2)) ≤ σ x0 := hC.mono.monotoneOn (by constructor <;> norm_num) hx9
        (by linarith [hx0'.1])
      refine h1.trans (le_of_not_gt fun h => ?_)
      have h2 := f1 hw hσx h
      have h3 : α = φ (σ x0) := hαx0
      rw [hws, ← h3] at h2
      exact not_lt.2 hs.1 h2
    -- the discs of the tubes are far from the arc
    have hoff : ∀ i ≤ K, Disjoint (closure (N11_4D.disc (e.turn (μ.run (p i))) ρ))
        (d.part α β).trace := by
      intro i hi
      refine Set.disjoint_left.2 fun q hq hqt => ?_
      obtain ⟨w, hw, hwd⟩ := hfar q hqt
      have h1 := closure_disc hq
      rw [← sdist_turn e (e.turn (μ.run (p i))) q, turn_turn] at h1
      have h2 := hgap (p i) (hp i hi) w hw
      have h3 := CurveBorel.sdist_triangle (μ.run (p i)) (e.turn q) (μ.run w)
      have h4 : ρ ≤ g / 4 := hρr.trans (min_le_right _ _)
      linarith
    rw [show (fun y : Curve => y.map e.turn) y = d.part α β from hpart]
    refine ⟨⟨c, α, β, hc, hm, hα0, hαβ, hβ1, rfl⟩, hsimple, hstage, hstr, fun k hk => ?_⟩
    have patch : ∀ (M' : ℕ) (n : ℝ), M' ≤ K → k + 1 < (tubeOf e H μ p ρ L n M').n →
        Disjoint (closure ((tubeOf e H μ p ρ L n M').patch k)) (d.part α β).trace := by
      intro M' n hM' hkn
      have hn' : (tubeOf e H μ p ρ L n M').n = M' + 2 := rfl
      have hkM : k ≤ M' := by omega
      unfold tubeOf
      rw [N11_4Tu.patch_disc (by omega) hkM]
      exact (hoff (k - 1) (by omega)).mono_left (closure_mono sdiff_subset)
    exact ⟨patch M n1 hMK, patch K n2 le_rfl⟩

end IGBlueprint.Lib.N11_4Ce
