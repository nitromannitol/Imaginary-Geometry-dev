import IGBlueprint.Lib.N11_4SqfSid
import IGBlueprint.Lib.N11_4ShhUnq
import IGBlueprint.Lib.N11_4ShaWal

/-! # Node 11.4, the middle of a walk, `EdgeStep`: the times of the records

`rec_conv`: a record is a piece of its curve. `clk_P`: what is seen of the path is its last piece. `clk_y`: the record of the first walk is a piece; what is before and
after it lies in the windows of the two ends. `run_in`: a simple path along a simple arc, from its first point, runs once along it. `head_P`: in the window of an
end without a box the path has run along the ray, or along the first walk. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_3Fin (seg)
open IGBlueprint.Lib.N11_4Sdj (Geo Zn oth fst₁ dir CutAll Tm)

local notation "I" => Icc (0 : ℝ) 1

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

theorem part_img (c : Curve) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : (c.part s t).trace = c.run '' uIcc s t := by
  rw [N11_4Ssn.part_run, N11_3Fin.seg_trace (N11_3Fin.run_cont c) hs ht]

/-- A piece of a curve is one arc. -/
theorem rec_conv (e : End) {c : Curve} (hc : c.Simple) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) {p q r : ℝ} (hp : p ∈ I) (hr : r ∈ I) (hpq : p ≤ q) (hqr : q ≤ r)
    (h1 : fr e c p ∈ (c.part s t).trace) (h2 : fr e c r ∈ (c.part s t).trace) : fr e c q ∈ (c.part s t).trace := by
  rw [part_img c hs ht] at h1 h2 ⊢
  have sub : uIcc s t ⊆ I := (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset hs ht
  have oc : (uIcc s t).OrdConnected := ordConnected_uIcc
  have key : ∀ x ∈ I, c.run x ∈ c.run '' uIcc s t → x ∈ uIcc s t := by
    rintro x hx ⟨y, hy, k⟩
    rwa [← hc (sub hy) hx k]
  cases e
  · exact ⟨q, oc.out (key p hp h1) (key r hr h2) ⟨hpq, hqr⟩, rfl⟩
  · exact ⟨1 - q, oc.out (key _ (flipI hr) h2) (key _ (flipI hp) h1) ⟨by linarith, by linarith⟩, rfl⟩

/-- What the reference sees of the middle is one arc. -/
theorem recX_conv (h : Ready Φ N₀ B₀ z) {p q r : ℝ} (hp : p ∈ I) (hr : r ∈ I) (hpq : p ≤ q) (hqr : q ≤ r) (h1 : fr Φ.a z.x p ∈ recX Φ z) (h2 : fr Φ.a z.x r ∈ recX Φ z) :
    fr Φ.a z.x q ∈ recX Φ z := by
  obtain ⟨φ, V, L, -⟩ := h.lane
  exact rec_conv Φ.a L.mid.2.1 (cut_mem _ _) (cut_mem _ _) hp hr hpq hqr h1 h2

/-- The times of the path. -/
structure ClkP (Φ : Strand A) (z : Pt) (σ τ : ℝ) : Prop where
  s0 : σ ∈ Icc 0 τ
  t0 : τ ∈ I
  path : Φ.path z.P = seg z.P.run 0 τ
  one : z.u.1 = seg z.P.run σ τ
  two : z.m = seg z.P.run τ 1
  seen : recP z = z.P.run '' Icc σ 1
  near : (Φ.path z.P).trace ⊆ wnd Φ Φ.a

theorem clk_P (G : Geo Φ) (B : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : ∃ σ τ, ClkP Φ z σ τ := by
  have e := (P_eq h hi).1
  obtain ⟨σ, τ, C⟩ := N11_4Ssa.cut_front G h.way.front
  have cr := N11_3Fin.run_cont z.P
  have hσ : σ ∈ I := ⟨C.hσ.1, C.hσ.2.trans C.hτ.2⟩
  have l2 : (z.u.2.join z.u.1).finish = z.m.start := (N1_1.join_finish _ _ (linked_u h)).trans h.link.symm
  have hm : z.m = seg z.P.run τ 1 := by
    have h1 := N11_4Shh.after_nc l2 (N11_4Shh.simple_nt h.way.simple)
    have h3 : (z.u.2.join z.u.1).join z.m = way z.u z.m := rfl
    rw [h3, C.head, ← C.path] at h1
    rw [e, ← N11_4Sdj.after_path C.hτ C.path]
    exact h1.symm
  refine ⟨σ, τ, C.hσ, C.hτ, e ▸ C.path, e ▸ C.fst, hm, ?_, e ▸ N11_4Ssa.way_near G B h⟩
  unfold recP
  rw [hm, C.fst, ← e, N11_3Fin.seg_trace cr hσ C.hτ, N11_3Fin.seg_trace cr C.hτ i1, uIcc_of_le C.hσ.2, uIcc_of_le C.hτ.2, ← image_union, Icc_union_Icc_eq_Icc C.hσ.2 C.hτ.2]

theorem a_top (hi : Φ.i = false) : Φ.a = .top ∧ Φ.b = .bottom := by
  constructor
  · show endA Φ.i = _; rw [hi]; rfl
  · show endB Φ.i = _; rw [hi]; rfl

/-- The times of the record of the first walk. -/
structure ClkY (Φ : Strand A) (y : Curve) (r₀ r₁ : ℝ) : Prop where
  h0 : 0 ≤ r₀
  h1 : r₁ ≤ 1
  le : r₀ ≤ r₁
  seen : (Φ.seen y).1.trace = fr Φ.a y '' Icc r₀ r₁
  pre : ∀ u ∈ Icc 0 r₀, fr Φ.a y u ∈ wnd Φ Φ.a
  post : ∀ u ∈ Icc r₁ 1, fr Φ.a y u ∈ wnd Φ Φ.b
  flat : Flat Φ.i Φ.a Φ.u → ∀ u ∈ Icc 0 r₀, fr Φ.a y u ∈ closure Φ.s.physicalRay

theorem clk_y (G : Geo Φ) (hi : Φ.i = false) (h : Ready Φ N₀ B₀ z) : ∃ r₀ r₁, ClkY Φ z.y r₀ r₁ := by
  have fy := h.around.first hi
  have hs : z.y.Simple := fy.1
  have yr := N11_3Fin.run_cont z.y
  obtain ⟨r, w, tm, R, -⟩ := N11_4Sdj.all_times G.first N11_4Sdj.first_before (N11_4Sdj.first_test fy)
  have q1 := (N11_4Sdj.read_chord (Φ := fst₁ Φ) (g := (fst₁ Φ).V) (fun _ => rfl) G.first hs R).1
  have K := R .bottom
  have mb : r .bottom ∈ I := K.memσ
  have mt : 1 - r .top ∈ I := K.memβ
  have lt : r .bottom < 1 - r .top := K.lt
  obtain ⟨ea, eb⟩ := a_top hi
  have q2 : (Φ.seen z.y).1 = seg z.y.run (r .bottom) (1 - r .top) := by
    unfold Strand.seen
    rw [ite_eq_right (by simp [hi])]
    exact q1
  have fe : ∀ u, fr Φ.a z.y u = z.y.run (1 - u) := fun u => by rw [ea]; rfl
  refine ⟨r .top, 1 - r .bottom, by linarith [mt.2], by linarith [mb.1], by linarith, ?_, fun u hu => ?_, fun u hu => ?_, fun hf u hu => ?_⟩
  · rw [q2, N11_3Fin.seg_trace yr mb mt, uIcc_of_le lt.le]
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by rw [fe, sub_sub_cancel]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, (fe u).symm⟩
  · rw [ea]
    have o : oth .bottom = .top := rfl
    exact K.near_b (1 - u) ⟨by rw [o]; linarith [hu.2], by linarith [hu.1]⟩
  · rw [fe, eb]
    exact K.near_a (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · have hf' : Φ.a.wallValue Φ.u = 0 := by unfold Flat at hf; simpa [hi] using hf
    rw [ea] at hf'
    have k := (tm .top).flat (show Flat true .top Φ.u by unfold Flat; simp [hf']) u ⟨hu.1, hu.2.trans (tm .top).at_.le.2⟩
    rw [fe]; exact k

/-- **A simple path along a simple arc runs once along it.** -/
theorem run_in {R g : ℝ → Sph} {s c : ℝ} (hR : ContinuousOn R I) (iR : InjOn R I) (hs : 0 ≤ s) (hg : ContinuousOn g (Icc 0 s)) (ig : InjOn g (Icc 0 s))
    (sub : ∀ x ∈ Icc 0 s, g x ∈ R '' I) (e0 : g 0 = R 0) (hc : c ∈ I) (e1 : g s = R c) : g '' Icc 0 s = R '' Icc 0 c := by
  have hit : ∀ u ∈ Icc 0 s, ∀ x ∈ I, g u = R x → ∀ y ∈ Icc 0 x, ∃ v ∈ Icc 0 u, g v = R y := by
    intro u hu x hx eu y hy
    have hyI : y ∈ I := ⟨hy.1, hy.2.trans hx.2⟩
    obtain ⟨v, hv, ⟨p, hp, ep⟩, q, hq, eq⟩ := meet (S := R '' Icc 0 y) (T := R '' Icc y 1) hu.1 (hg.mono (Icc_subset_Icc le_rfl hu.2)) (arc_cl hR le_rfl hyI.2) (arc_cl hR hy.1 le_rfl)
      (fun v hv => by
        obtain ⟨p, hp, ep⟩ := sub v ⟨hv.1, hv.2.trans hu.2⟩
        exact (le_total p y).imp (fun k => ⟨p, ⟨hp.1, k⟩, ep⟩) fun k => ⟨p, ⟨k, hp.2⟩, ep⟩) (e0 ▸ ⟨0, ⟨le_rfl, hy.1⟩, rfl⟩) (eu ▸ ⟨x, ⟨hy.2, hx.2⟩, rfl⟩)
    have := iR ⟨hp.1, hp.2.trans hyI.2⟩ ⟨hy.1.trans hq.1, hq.2⟩ (ep.trans eq.symm)
    have e : p = y := le_antisymm hp.2 (this ▸ hq.1)
    exact ⟨v, hv, by rw [← ep, e]⟩
  have hsI : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, hx, ex⟩ := sub u hu
    refine ⟨x, ⟨hx.1, not_lt.1 fun k => ?_⟩, ex⟩
    obtain ⟨v, hv, ev⟩ := hit u hu x hx ex.symm c ⟨hc.1, k.le⟩
    have := ig ⟨hv.1, hv.2.trans hu.2⟩ hsI (ev.trans e1.symm)
    have e2 : u = s := le_antisymm hu.2 (this ▸ hv.2)
    rw [e2, e1] at ex
    exact k.ne' (iR hx hc ex)
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, hv, ev⟩ := hit s hsI c hc e1 y hy
    exact ⟨v, hv, ev⟩

/-- In the window of an end without a box the path has run along the ray, or along the first walk. -/
theorem head_P {σ τ : ℝ} (C : ClkP Φ z σ τ) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hB : ¬Boxed Φ.i Φ.a Φ.u) {s : ℝ} (hs : s ∈ I) (hw : z.P.run s ∈ wnd Φ Φ.a) :
    (Flat Φ.i Φ.a Φ.u → z.P.run '' Icc 0 s ⊆ closure Φ.s.physicalRay) ∧ (Twin Φ.i Φ.a Φ.u → z.P.run '' Icc 0 s ⊆ z.y.trace) := by
  have cr := N11_3Fin.run_cont z.P
  have hl : z.μ = .launch := by
    cases hz : z.μ with
    | fresh => exact absurd (h.fresh hz).1 hB
    | launch => rfl
    | idle => exact absurd hz hi
  have pth : ∀ x ∈ Icc 0 τ, z.P.run x ∈ (Φ.path z.P).trace := fun x hx => by
    rw [C.path]; exact (N11_4Rdn.seg_mem cr i0 C.t0 C.t0.1).2 ⟨x, hx, rfl⟩
  have dep := h.way.dep
  rw [← (P_eq h hi).1] at dep
  obtain ⟨d, h1, h2, h3, h4⟩ := (h.launch hl).2.2.2.1.free hB
  rw [C.two] at h1 h2
  obtain ⟨u, hu, ⟨h3', h4'⟩, hoff⟩ := (N11_4Sdj.prefix_iff cr C.t0 i1 C.t0.2 (P := fun d => (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
    (Twin Φ.i Φ.a Φ.u → d.trace ⊆ z.y.trace)) (Z := wnd Φ Φ.a)).1 ⟨d, h1, ⟨h3, fun ht => by
      refine (N11_4Ssn.prefix_sub (h4 ht)).trans ?_
      refine Subset.trans ?_ (N11_4Sha.out_tr Φ.a z.y).subset
      exact aft _ _⟩, h2⟩
  have hsu : s ≤ u := not_lt.1 fun k => hoff s ⟨k.le, hs.2⟩ hw
  have two : ∀ x ∈ Icc 0 s, x ∈ Icc 0 τ ∨ z.P.run x ∈ (seg z.P.run τ u).trace := fun x hx => by
    rcases le_total x τ with k | k
    · exact .inl ⟨hx.1, k⟩
    · exact .inr ((N11_4Rdn.seg_mem cr C.t0 ⟨C.t0.1.trans hu.1, hu.2⟩ hu.1).2 ⟨x, ⟨k, hx.2.trans hsu⟩, rfl⟩)
  constructor
  · rintro hf _ ⟨x, hx, rfl⟩
    exact (two x hx).elim (fun k => dep.flat hf (pth x k)) fun k => h3' hf k
  · rintro ht _ ⟨x, hx, rfl⟩
    refine (two x hx).elim (fun k => ?_) fun k => h4' ht k
    have := pth x k
    rw [dep.twin ht] at this
    exact (N11_4Sha.out_tr Φ.a z.y).subset (IGBlueprint.R11w.Rdm.through_sub _ _ this)
where
  aft (c : Curve) (K : Set Sph) : (c.after (c.through K)).trace ⊆ c.trace := by
    have ex : ∃ b, ∃ t ∈ unitInterval, c.part 0 t = c.through K ∧ c.part t 1 = b := ⟨_, _, cut_mem c K, rfl, rfl⟩
    obtain ⟨t, ht, -, e⟩ := Classical.epsilon_spec ex
    show (Classical.epsilon _ : Curve).trace ⊆ _
    rw [← e]
    exact part_sub c ht ⟨zero_le_one, le_rfl⟩

end IGBlueprint.Lib.N11_4Sqf
