import IGBlueprint.Lib.N11_4SrcFre

/-! # Node 11.4, the middle of a walk, `SiteStepA`: what the records see

`Sit.known`: off `N` and `C` the banks are seen by the records. The middle and the followed first walk are read from the key; where the first walk runs along the
wall (`flat_seen`), its record begins at the level `0`, up to which the wall lies in `N`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Src
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sqg (HullA Sound arcX arcY)
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

/-- A point on the arc of a curve, seen from the shields, is on the curve. -/
theorem key_sub (S : Sound Φ) {c : Curve} {p : Sph} (h : zt Φ p ∈ (Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) c).trace) : p ∈ c.trace := by
  rw [N11_4Srb.near_eq S] at h
  have h1 := N11_4Scw.pre_sub (N11_4Scw.cut_prefix _ _) h
  rw [N11_4Sha.out_tr, N11_4Srd.zoom_trace, ← show Φ.h Φ.a = Φ.J₀.deep Φ.D₀ from S.ok.tied₀.deep] at h1
  obtain ⟨q, hq, e⟩ := h1
  exact zm_inj _ _ e ▸ hq

namespace Sit

variable (T : Sit Φ N₀ B₀ z N C)
include T

theorem x_seen {p : Sph} (hp : p ∈ z.x.trace) (hN : zt Φ p ∉ N) (hC : zt Φ p ∉ C) : p ∈ (Φ.C.middle Φ.L Φ.D false z.x).trace := by
  have h1 := ((T.flank_x.1.cov p hp).resolve_left hN).resolve_left hC
  have e1 : (key Φ z).1.1 Φ.s.opp = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) z.x := by
    show Φ.J₀.nearArc _ (flk Φ z.x z.y Φ.s.opp) = _
    unfold flk; rw [ite_eq_right opp_ne]
  unfold arcX at h1
  rw [e1, N11_4Srb.mid_key T.S T.r.1.around.mid] at h1
  exact key_sub T.S h1

theorem twin_seen (ht : Twin Φ.i Φ.a Φ.u) {p : Sph} (hp : p ∈ z.y.trace) (hN : zt Φ p ∉ N) (hC : zt Φ p ∉ C) : p ∈ (Φ.seen z.y).1.trace := by
  have h1 := (((T.flank_twin ht).1.cov p hp).resolve_left hN).resolve_left hC
  have hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u := fun hb => by
    unfold N11_4Sde.Boxed at hb; rw [ht.1, ite_eq_right Bool.false_ne_true] at hb
    exact absurd ht.2 (not_lt.2 hb.le)
  have e1 : (key Φ z).1.1 Φ.s = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) z.y := by
    show Φ.J₀.nearArc _ (flk Φ z.x z.y Φ.s) = _
    unfold flk; rw [ite_eq_left rfl, ht.1]; rfl
  unfold arcY at h1
  rw [ite_eq_right hb, ite_eq_left ht, e1, N11_4Srb.twin_key T.S (T.r.1.around.first ht.1) ht] at h1
  exact key_sub T.S h1

/-- Where the first walk runs along the wall. -/
theorem flat_seen (hf : Flat Φ.i Φ.a Φ.u) (hi : Φ.i = false) {p : Sph} (hp : p ∈ z.y.trace) (hN : zt Φ p ∉ N) (hC : zt Φ p ∉ C) : p ∈ (Φ.seen z.y).1.trace := by
  have L0 := T.L0
  have G := T.geo
  have hy := T.r.1.around.first hi
  have hw := T.near_wnd (hy.2.1.2.2 hp) hC
  have ray : p ∈ closure Φ.s.physicalRay :=
    ((N11_4Sha.ray_wal (N11_4Ssa.first_of T.r.1) (e := Φ.a) (T.flat_le hf)).subset ⟨by rw [N11_4Sha.wal_down hi]; exact hp, hw⟩).1
  have u0 : Φ.a.wallValue (Φ.p.wall Φ.s) = 0 := by
    unfold Flat at hf; rw [hi] at hf; exact hf
  have cr := N11_3Fin.run_cont z.y
  obtain ⟨t, w, h1, -, -⟩ := N11_4Sdj.all_times G.first N11_4Sdj.first_before (N11_4Sdj.first_test hy)
  have las : ∀ e : End, N11_4Srb.Las e (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true e) (dir true e z.y.run) (t e) := fun e => by
    have E := (h1 e).at_
    refine ⟨E.memθ, E.at_v, E.v_off, fun u hu => N10_9Fin.near_mono ?_ (E.near u ⟨hu.1, hu.2.trans E.le.2⟩)⟩
    have := G.first.deep e
    have := G.first.pos
    linarith
  have es : (Φ.seen z.y).1 = N14_1.centralRecordRead (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) z.y := by
    unfold Strand.seen; rw [hi]; rfl
  have key : Φ.a.outward (N14_1.centralRecordRead (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) z.y) = seg (dir true Φ.a z.y.run) (t Φ.a) (1 - t (oth Φ.a)) :=
    N11_4Srb.rec_out hy.1 (fun e => G.first.V_closed e) (las Φ.a) (las (oth Φ.a))
  have le := N11_4Srb.las_le (las Φ.a) (las (oth Φ.a))
  rw [es, ← N11_4Sha.out_tr Φ.a, key]
  have m1 : (1 : ℝ) - t (oth Φ.a) ∈ I := ⟨sub_nonneg.2 (las _).mem.2, by linarith [(las (oth Φ.a)).mem.1]⟩
  obtain ⟨u, hu, e⟩ : p ∈ fr Φ z.y '' I := by rw [fr_trace]; exact hp
  refine (seg_mem (dir_cont cr) (las _).mem m1 le).2 ⟨u, ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩, e⟩
  · have E := (h1 Φ.a).at_
    have nw : ¬(0 : ℝ) < Φ.a.wallValue (Φ.p.wall Φ.s) := by rw [u0]; exact lt_irrefl _
    have W := (N11_4Sdj.V_flat (Φ := fst₁ Φ) (e := Φ.a) nw).2
    have hn : fr Φ z.y u ∈ Φ.a.near (Φ.h Φ.a) := by
      by_contra k2
      obtain ⟨v, hv, h5⟩ := meets' (e := Φ.a) (dir_cont (i := true) cr) (dir_ends (i := true) cr (seg_run z.y) hy.2.1).1 hu k2
      refine E.w_off v (mem_I I0 hu hv) (hv.2.trans_lt (k.trans_le E.le.2)) ?_
      rw [W]; exact h5
    have H := T.H.flat (by rw [T.S.b₀.at_, T.S.b₀.prof]; exact hf)
    rw [T.S.b₀.at_] at H
    rw [e] at hn
    exact hN (H ⟨ray_zm.2 ray, subset_closure ((zt_near Φ p 0).2 (by rw [add_zero]; exact hn))⟩)
  · have E := (las (oth Φ.a)).near (1 - u) ⟨by linarith [hu.2], by linarith⟩
    rw [← N11_4Srb.dir_flip] at E
    rw [sub_sub_cancel] at E
    have d := G.deep Φ.a
    exact N11_4Srb.not_both (N10_9Fin.near_mono (by linarith) hw) (e ▸ E)

/-- **The clause `Known`.** -/
theorem known (hi : z.μ ≠ .idle) {p : Sph} (hN : zt Φ p ∉ N) (hC : zt Φ p ∉ C) : N11_4Sqg.Known Φ z p := by
  have h := T.r.1
  have out : ∀ q ∈ z.u.2.trace, zt Φ q ∈ N := by
    by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
    exacts [(T.box hb).out, T.out_free hb]
  refine ⟨fun k => T.x_seen k hN hC, fun k => ?_, fun k => Or.inl ?_⟩
  · rw [N11_4Sqf.P_trace h hi] at k
    rcases k with (k | k) | k
    exacts [absurd (out p k) hN, Or.inl k, Or.inr k]
  · rcases Bool.eq_false_or_eq_true Φ.i with hj | hj
    · rw [ite_eq_left hj]; exact Or.inl k
    rw [ite_eq_right (by rw [hj]; exact Bool.false_ne_true)]
    rcases states Φ.i Φ.a Φ.u with hb | hf | ht
    · have hw : p ∈ wnd Φ Φ.a := T.near_wnd (by rw [N11_4Sha.wal_down hj] at k; exact (h.around.first hj).2.1.2.2 k) hC
      have hv : Φ.i = false → Φ.a.wallValue Φ.u ≤ 0 := fun _ => by
        unfold N11_4Sde.Boxed at hb; rw [hj, ite_eq_right Bool.false_ne_true] at hb; exact hb.le
      exact Or.inr ⟨((N11_4Sha.ray_wal (N11_4Ssa.first_of h) hv).subset ⟨k, hw⟩).1, Or.inl ⟨hb, hw⟩⟩
    · rw [N11_4Sha.wal_down hj] at k; exact Or.inl (T.flat_seen hf hj k hN hC)
    · rw [N11_4Sha.wal_down hj] at k; exact Or.inl (T.twin_seen ht k hN hC)

end Sit

end IGBlueprint.Lib.N11_4Src
