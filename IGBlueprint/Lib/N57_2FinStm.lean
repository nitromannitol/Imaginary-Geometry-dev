import IGBlueprint.Lib.N57_2FinLcr
import IGBlueprint.Lib.N57_2FinMst
import IGBlueprint.Lib.N63_7FinCur
import IGBlueprint.Lib.N49_5FinMvb

/-!
# Node 57.2, `RayStep`: the first part of a bank (deterministic)

`free_pt`: off the past path the lifted chart sends boundary points to boundary points. `start_step`: up to a cut the first part of the outward bank is
a start of the image of the first part of the later outward bank. `stem_of`: so if each of these images is a start of a curve `R` which stays in the
half-plane before its end, then the first part of the outward bank is `R`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N49_2Fin (RR JR cr tl ul)
open IGBlueprint.Lib.N49_1Fin (RT Cu)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverTip_exp deck_eq_of_cover_exp_eq)
open IGBlueprint.Lib.N23_1Fin (AllGen real_mem_liftSet exp_mem_circle_iff)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N63_7Fin (Fo Fo_cov Fo_cont part_begin part_image first_or hit out_cont cover_out)

local notation "I" => unitInterval
local notation "fr" => (frontier half : Set Sph)

theorem fr_iff {x : Sph} : x ∈ fr ↔ x ∈ closure half ∧ x ∉ half := by rw [N17_2Far.isOpen_half.frontier_eq]; exact Iff.rfl

/-- **Off the past path boundary points go to boundary points.** -/
theorem free_pt {W : Angle} (hA : AllGen W) {T : ℝ≥0} {w : Sph} (hw : w ∈ closure half) (h0 : w ≠ pt 0) (hn : w ∉ half) (hq : ph W T (wc w) ∉ Str W T) :
    Ph W T w ∉ half := by
  intro hc
  have him := real_of hw hn h0
  have e0 : ((wc w).re : ℂ) = wc w := Complex.ext (by simp) (by simpa using him.symm)
  have h1 := half_wc hc
  rw [show Ph W T w = wp (ph W T (wc w)) from ite_eq_right h0, wc_wp] at h1
  have h2 := real_mem_liftSet hA.cont (hA.gen0 T) hA.tip0.continuousOn ((wc w).re + W T)
  have e1 : (((wc w).re + W T : ℝ) : ℂ) = wc w + W T := by push_cast; rw [e0]
  rw [e1] at h2
  have h1' : 0 < (radialCoverInv W T (wc w + W T)).im := by unfold ph at h1; simpa using h1
  rcases h2 with h3 | ⟨r, hr, h3⟩
  · exact h1'.ne' (exp_mem_circle_iff.1 h3)
  · rw [← radialCoverTip_exp hA.cont (hA.gen0 r)] at h3
    obtain ⟨j, hj⟩ := deck_eq_of_cover_exp_eq h3.symm
    exact hq ⟨r, hr.2, j, by unfold ph; rw [hj]; ring⟩

/-- The target is an inner point. -/
theorem out_zero_half {v : ℂ} (hv : v ∈ H) : coverOut v (pt 0) ∈ half := by
  show exchange (diskToHalf v (coverDisk v (pt 0))) ∈ half
  rw [cov_zero]
  obtain ⟨z, hz, e⟩ := N57_1Fin.inner_half hv (z := 0) (by simp [D])
  rw [← e, N33_1Fin.exchange_pt (H_ne hz)]
  exact ⟨_, neg_inv_mem hz, rfl⟩

variable {K : ℝ} {s : Side} {v : ℂ} {n : ℕ} {g : HField} {t : ℝ≥0} {κ κ' : ℝ≥0 → ℝ}

/-- **The first part of the bank up to a cut.** -/
theorem start_step (h : Pth K s v g) (hv : v ∈ H) (c : Cl K s v n g t κ κ') (e : Side) {R : Curve}
    (hR : ((((Zb K s n (gN K s v n g) e).map (coverOut (ul s n))).through fr).map (Fo (cr K s v g (tl K s v n g)))).Prefix R) {φ : ℝ → ℝ}
    (hφ : Clocked (fun u => coverOut v ((geometricBanks K (s.rootWord K) v g e).run u)) φ) :
    ∃ b ∈ I, (((geometricBanks K (s.rootWord K) v g e).map (coverOut v)).part 0
        (min (φ b) (((geometricBanks K (s.rootWord K) v g e).map (coverOut v)).firstTime fr))).Prefix R ∧
      ∀ x ∈ I, b < x → (geometricBanks K (s.rootWord K) v g e).run x ∈ (liftC (RR K s v g)).run '' Icc 0 (κ (tl K s v n g + t)) := by
  have L := c.L
  have G := img h.fine.whole' h.gen h.isb c.k L
  have hcut := L.k'.cut_later h.gen L.S.gen L.S.later L.S.whole L.pos L.cut
  obtain ⟨b, hb, hBt, τ, t1, t2, t3, t4, t5⟩ := (c.loc h hv).clk e
  have hC : Cu (cr K s v g (tl K s v n g)) := (c.loc h hv).cu
  have ev : (cr K s v g (tl K s v n g)).v = ul s n := (Sn_v c.mem).2
  have hO := h.occ.2.1
  have hO' := L.S.occ.2.1
  have hZs : (geometricBanks K (s.rootWord K) v g e).Simple := ((c.loc h hv).arc e).simple
  change ∀ u ∈ Icc 0 b, (geometricBanks K (s.rootWord K) v g e).run (τ u) = Ph (RR K s v g).W (tl K s v n g) ((Zb K s n (gN K s v n g) e).run u) at t5
  set c₀ := cr K s v g (tl K s v n g) with hc₀
  set Z := geometricBanks K (s.rootWord K) v g with hZ
  set Z' := Zb K s n (gN K s v n g) with hZ'
  set v' := ul s n with hv'
  have hvm : v' ∈ H := N49_2Fin.ul_mem s n
  have hsub' : (Z' e).trace ⊆ closure half := (walk_closed e).trans L.S.is.sub
  have hbI : b ∈ Icc (0:ℝ) b := ⟨hb.1.le, le_rfl⟩
  have hI : ∀ u ∈ Icc 0 b, u ∈ I := fun u hu => ⟨hu.1, hu.2.trans hb.2.le⟩
  have hτI : ∀ u ∈ Icc 0 b, τ u ∈ I := fun u hu => ⟨(t4 u hu).1, (t4 u hu).2.le⟩
  refine ⟨τ b, hτI b hbI, ?_, fun x hx hbx => ?_⟩
  swap
  · refine tail_pts h.isb G.cut (run_mem _ hx) fun hm => ?_
    rw [G.eq e, N54_1Fin.trace_map_on ((Ph_cont h.gen).mono ((walk_closed e).trans G.half))] at hm
    obtain ⟨w, hw, e2⟩ := hm
    have hw' : w ∈ (Z' e).run '' Icc 0 b := hBt ▸ hw
    obtain ⟨u, hu, rfl⟩ := hw'
    have e4 := hZs (hτI u hu) hx ((t5 u hu).trans e2)
    exact absurd (t2.monotoneOn hu hbI hu.2) (not_le.2 (e4 ▸ hbx))
  have oZ : ContinuousOn (coverOut v) (Z e).trace := out_cont hv hO e
  have oZ' : ContinuousOn (coverOut v') (Z' e).trace := out_cont hvm hO' e
  let F : ℝ → Sph := fun u => coverOut v ((Z e).run u)
  let F' : ℝ → Sph := fun u => coverOut v' ((Z' e).run u)
  have hF : ContinuousOn F I := oZ.comp (N17_2Window.continuous_run _).continuousOn fun u hu => run_mem _ hu
  have hF' : ContinuousOn F' I := oZ'.comp (N17_2Window.continuous_run _).continuousOn fun u hu => run_mem _ hu
  obtain ⟨φ', hφ'⟩ := exists_clocked hF'
  set A := (Z e).map (coverOut v) with hA
  set A' := (Z' e).map (coverOut v') with hA'
  have rA : ∀ u ∈ I, A.run (φ u) = F u := hφ.run
  have rA' : ∀ u ∈ I, A'.run (φ' u) = F' u := hφ'.run
  set p := A.firstTime fr with hp
  have hpI : p ∈ I := N4_1.firstTime_mem _ _
  have hpI' : A'.firstTime fr ∈ I := N4_1.firstTime_mem _ _
  -- the two functions correspond
  have hcor : ∀ u ∈ Icc 0 b, F (τ u) = Fo c₀ (F' u) := fun u hu => by
    have h1 := Fo_cov hC h.gen h.fine.start (hsub' (run_mem (Z' e) (hI u hu)))
    rw [ev] at h1
    show coverOut v ((Z e).run (τ u)) = _
    rw [t5 u hu]; exact h1.symm
  have hback : ∀ u ∈ Icc 0 b, F' u ∈ fr → F (τ u) ∈ fr := fun u hu hf => by
    have hw := hsub' (run_mem (Z' e) (hI u hu))
    have hw0 : (Z' e).run u ≠ pt 0 := fun h0 => by
      have : F' u = coverOut v' (pt 0) := congrArg (coverOut v') h0
      exact (fr_iff.1 hf).2 (this ▸ out_zero_half hvm)
    have hwn : (Z' e).run u ∉ half := fun h1 => (fr_iff.1 hf).2 ((N49_5Fin.cover_half hvm hw hw0).2 h1)
    have hwB : (Z' e).run u ∈ (Tb Z' (liftC (RT K v' (gN K s v n g))) (κ' t) e).trace := by
      have : (Z' e).run u ∈ (Z' e).run '' Icc 0 b := ⟨u, hu, rfl⟩
      rw [← hBt] at this; exact this
    have h5 := (L.S.is.tb hcut).1
    have hfree := L.k'.free h.gen L.S.gen L.S.later L.S.whole L.pos L.cut (((pre_of_ordered h5.ord).back e).1 hwB) hw0
    have h6 := free_pt h.gen hw hw0 hwn hfree
    show coverOut v ((Z e).run (τ u)) ∈ fr
    rw [t5 u hu]
    have h7 : Ph (RR K s v g).W (tl K s v n g) ((Z' e).run u) ∈ closure half := Ph_mem h.gen hw
    exact fr_iff.2 ⟨cover_out hv h7, fun h8 => h6 ((N49_5Fin.cover_half hv h7 (fun h9 => hw0 (Ph_ne.1 h9))).1 h8)⟩
  -- the time
  have hψc : ContinuousOn (fun u => φ (τ u)) (Icc 0 b) := hφ.toClk.cont.comp t1 hτI
  have hψm : MonotoneOn (fun u => φ (τ u)) (Icc 0 b) := fun x hx y hy hxy => hφ.mono (hτI x hx) (hτI y hy) (t2.monotoneOn hx hy hxy)
  have hψ0 : φ (τ 0) = 0 := by rw [t3]; exact hφ.toClk.zero
  set q := min (φ (τ b)) p with hq
  have hq0 : 0 ≤ q := le_min (hφ.maps (hτI b hbI)).1 hpI.1
  obtain ⟨u₀, hu₀, hle⟩ : ∃ u₀, u₀ ∈ {u ∈ Icc 0 b | φ (τ u) = q} ∧ ∀ u ∈ {u ∈ Icc 0 b | φ (τ u) = q}, u₀ ≤ u := by
    have hcl : IsClosed {u ∈ Icc 0 b | φ (τ u) = q} := hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hne : {u ∈ Icc 0 b | φ (τ u) = q}.Nonempty := by
      obtain ⟨u, hu, e1⟩ := intermediate_value_Icc hb.1.le hψc (show q ∈ Icc (φ (τ 0)) (φ (τ b)) from ⟨by rw [hψ0]; exact hq0, min_le_left _ _⟩)
      exact ⟨u, hu, e1⟩
    exact (isCompact_Icc.of_isClosed_subset hcl fun u hu => hu.1).exists_isLeast hne
  obtain ⟨hu1, hu2⟩ := hu₀
  have hlt : ∀ u ∈ Icc 0 b, u < u₀ → F' u ∉ fr := fun u hu hlt hf => by
    have h1 : φ (τ u) < q := lt_of_le_of_ne (hu2 ▸ hψm hu hu1 hlt.le) fun h1 => absurd (hle u ⟨hu, h1⟩) (not_le.2 hlt)
    have h2 := hback u hu hf
    have h3 : A.run (φ (τ u)) ∈ fr := by rw [rA _ (hτI u hu)]; exact h2
    exact absurd (N4_1.firstTime_le (hφ.maps (hτI u hu)) h3) (not_le.2 (h1.trans_le (min_le_right _ _)))
  have hu0I := hI u₀ hu1
  have hp' : φ' u₀ ≤ A'.firstTime fr := by
    by_contra hn
    have hn := not_le.1 hn
    have h1 : A'.run (A'.firstTime fr) ∈ fr :=
      (first_or isClosed_frontier).resolve_left fun h1 => absurd (hφ'.maps hu0I).2 (not_le.2 (h1 ▸ hn))
    obtain ⟨u, hu, e1⟩ := hφ'.surj hpI'
    have h2 : u < u₀ := not_le.1 fun h2 => absurd (hφ'.mono hu0I hu h2) (not_le.2 (e1.symm ▸ hn))
    rw [← e1, rA' u hu] at h1
    exact hlt u ⟨hu.1, h2.le.trans hu1.2⟩ h2 h1
  -- the two parts
  have hsm : ∀ x ∈ I, 0 + (u₀ - 0) * x ∈ Icc 0 u₀ := fun x hx => ⟨by nlinarith [hx.1, hu1.1], by nlinarith [hx.2, hu1.1]⟩
  have hss : Icc 0 u₀ ⊆ Icc 0 b := Icc_subset_Icc le_rfl hu1.2
  have e1 : A.part 0 q = Curve.ofFun fun x => F (τ (0 + (u₀ - 0) * x)) := by
    have := part_of (d := A) (G := fun u => F (τ u)) (σ := fun u => φ (τ u)) (a := 0) (b := u₀) hu1.1 (hψc.mono hss) (hψm.mono hss)
      fun u hu => rA _ (hτI u (hss hu))
    simp only [hψ0, hu2] at this
    exact this
  have e2 : A'.part 0 (φ' u₀) = Curve.ofFun fun x => F' (u₀ * x) := part_begin hφ' hu0I
  have hm0 : ∀ x ∈ I, u₀ * x ∈ Icc 0 b := fun x hx => by have := hss (hsm x hx); simpa using this
  have hAcl : A'.trace ⊆ closure half := by
    rw [hA', N4_1.trace_map_compact (N9_8.isClosed_trace _).isCompact subset_rfl oZ']
    rintro _ ⟨x, hx, rfl⟩; exact cover_out hvm (hsub' hx)
  have hFoc := Fo_cont hC
  have c1 : ContinuousOn (fun x => F' (u₀ * x)) I := hF'.comp (by fun_prop) fun x hx => hI _ (hm0 x hx)
  have c2 : ContinuousOn (fun x => Fo c₀ (F' (u₀ * x))) I :=
    hFoc.comp c1 fun x hx => cover_out hvm (hsub' (run_mem (Z' e) (hI _ (hm0 x hx))))
  have e3 : (A'.part 0 (φ' u₀)).map (Fo c₀) = A.part 0 q := by
    rw [e1, e2, N62_7Fin.map_ofFun c1 c2]
    refine (N62_7Fin.ofFun_congr c2 fun x hx => ?_).symm
    have := hcor _ (hm0 x hx)
    show _ = F (τ (0 + (u₀ - 0) * x))
    rw [zero_add, sub_zero]; exact this.symm
  obtain ⟨β, hβ, e4⟩ := StrongMarkov.prefix_part (c := A') (hφ'.maps hu0I) hpI' hp'
  have hthr : (A'.part 0 (A'.firstTime fr)).trace ⊆ closure half := (N63_7Fin.trace_begin hpI').trans hAcl
  obtain ⟨β', hβ', e5, -⟩ := part_image (c := A'.part 0 (A'.firstTime fr)) (hFoc.mono hthr) hβ
  refine StrongMarkov.prefix_trans ⟨β', hβ', ?_⟩ hR
  rw [← e3, ← e4]; exact e5

end IGBlueprint.Lib.N57_2Fin
