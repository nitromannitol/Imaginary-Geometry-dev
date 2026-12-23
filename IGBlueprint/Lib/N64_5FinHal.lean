import IGBlueprint.Lib.N64_5FinMov
import IGBlueprint.Lib.N60_4FinMod
import IGBlueprint.Lib.N57_2FinGlw

/-!
# Node 64.5: a band in the half-plane with one walk replaced by a ray (the region)

`A` is a band in the closed half-plane from `0` to infinity. The walk of the side `σ` comes at the time `τ` to a point of the ray `σ`; before, it does not meet
this ray, and the other walk does not meet it at all. `C` is the pair in which the walk `σ` is continued along the ray to infinity. After the last contact `p`
before `τ` the two walks of `C` bound a region of the half-plane (`exists_region`); it is a new disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_times edge_free edge_unique across_sub open_sub contact_of contact_on disk_ne disk_closed)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of band_closed south_out)

local notation "I" => unitInterval

structure Dome (σ : Side) (A C : BankPair) (R : Curve) (r₀ τ m : ℝ) (χ₁ χ₂ : ℝ → ℝ) : Prop where
  weak : Weak A
  conn : IsPreconnected A.closedᶜ
  sub : A.closed ⊆ closure half
  disks : ∀ D ∈ A.disks, D.U ⊆ half
  st : ∀ s, (A s).start = pt 0
  fi : ∀ s, (A s).finish = pole
  rs : R.Simple
  r0 : R.start = pt 0
  r1 : R.finish = pole
  ray : R.openTrace = σ.physicalRay
  simple : (C σ).Simple
  eqO : C σ.opp = A σ.opp
  t1 : Trk id (A σ) 0 τ (C σ) 0 m χ₁
  t2 : Trk id R r₀ 1 (C σ) m 1 χ₂
  hr : 0 < r₀
  freeA : ∀ t ∈ Ioo 0 τ, (A σ).run t ∉ R.trace
  freeO : ∀ t ∈ Ioo (0 : ℝ) 1, (A σ.opp).run t ∉ R.trace

theorem zero_not_half : pt 0 ∉ half := N7_3Fin.realPt_zero ▸ N7_3Fin.realPt_not_half 0
theorem pole_not_half : pole ∉ half := N17_2Comp.pole_not_mem_half

/-- The open lower half-plane. -/
def lower : Set Sph := pt '' {z : ℂ | z.im < 0}

theorem lower_conn : IsPreconnected lower :=
  (convex_halfSpace_im_lt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

theorem south_lower : north (-1) ∈ lower := ⟨_, by simp, rfl⟩

theorem lower_off : Disjoint lower (closure half) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h
  exact (N9_4Fin.mem_shut.1 h).not_gt hz

theorem lower_or (x : Sph) : x ∈ lower ∨ x ∈ closure half := by
  induction x using OnePoint.rec with
  | infty => exact Or.inr N17_2Chart.pole_mem
  | coe z =>
    rcases lt_or_ge z.im 0 with h | h
    · exact Or.inl ⟨z, h, rfl⟩
    · exact Or.inr (N9_4Fin.mem_shut.2 h)

/-- An open connected set without lower points and without infinity is in the half-plane. -/
theorem in_half {V : Set Sph} (hV : IsOpen V) (h : Disjoint V lower) (hp : pole ∉ V) : V ⊆ half :=
  N60_4Fin.open_half hV (fun x hx => (lower_or x).resolve_left (disjoint_left.1 h hx)) hp

/-- The identity is the chart of the half-plane. -/
theorem half_chart : StripChart id half (pt 0) pole ∧ ∀ s, bank id s = s.physicalRay :=
  ⟨⟨⟨⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, bijOn_id _, continuousOn_id, fun _ _ _ => differentiableAt_id⟩, continuousOn_id⟩, rfl, rfl⟩,
    injOn_id _⟩, fun _ => image_id _⟩

theorem side_front {U V J : Set Sph} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) (h : U ∪ V = Jᶜ) : frontier U ⊆ J := by
  intro x hx
  rw [hU.frontier_eq] at hx
  by_contra hn
  have h1 : x ∈ U ∪ V := h ▸ hn
  exact disjoint_left.1 (hd.closure_left hV) hx.1 (h1.resolve_left hx.2)

namespace Dome

variable {σ : Side} {A C : BankPair} {R : Curve} {r₀ τ m : ℝ} {χ₁ χ₂ : ℝ → ℝ} (h : Dome σ A C R r₀ τ m χ₁ χ₂)
include h

theorem tau_mem {t : ℝ} (ht : t ∈ Icc 0 τ) : t ∈ I := h.t1.inI ht

theorem ray_mem {r : ℝ} (hr : r ∈ Icc r₀ 1) : r ∈ I := h.t2.inI hr

theorem runA {t : ℝ} (ht : t ∈ Icc 0 τ) : (C σ).run (χ₁ t) = (A σ).run t := h.t1.run t ht
theorem runR {t : ℝ} (ht : t ∈ Icc r₀ 1) : (C σ).run (χ₂ t) = R.run t := h.t2.run t ht

theorem ray_front : R.trace ⊆ frontier half := by
  rintro _ ⟨t, ht, rfl⟩
  have hf : pt 0 ∈ frontier half := N7_3Fin.realPt_zero ▸ N47_2Fin.realPt_front 0
  have hp : pole ∈ frontier half := by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N17_2Chart.pole_mem, pole_not_half⟩
  rcases ht.1.eq_or_lt with h1 | h1
  · rw [← h1]; exact (show R.run 0 = pt 0 from h.r0).symm ▸ hf
  rcases ht.2.eq_or_lt with h2 | h2
  · rw [h2]; exact (show R.run 1 = pole from h.r1).symm ▸ hp
  · have : R.run t ∈ R.openTrace := ⟨t, ⟨h1, h2⟩, rfl⟩
    rw [h.ray] at this
    obtain ⟨x, -, e⟩ := this
    rw [← e]; exact N47_2Fin.realPt_front x

theorem runO (t : ℝ) : (C σ.opp).run t = (A σ.opp).run t := by rw [h.eqO]

/-- The ray meets the other walk only at the two ends. -/
theorem ray_other {r : ℝ} (hr : r ∈ Icc r₀ 1) : R.run r ∈ (A σ.opp).trace ↔ r = 1 := by
  constructor
  · rintro ⟨u, hu, e⟩
    rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1] at e
      have : R.run r = R.run 0 := e.symm.trans ((h.st _).trans h.r0.symm)
      have := h.rs (h.ray_mem hr) mem0 this
      linarith [hr.1, h.hr]
    rcases hu.2.eq_or_lt with h2 | h2
    · rw [h2] at e
      have : R.run r = R.run 1 := e.symm.trans ((h.fi _).trans h.r1.symm)
      exact h.rs (h.ray_mem hr) mem1 this
    · exact absurd (e ▸ run_mem R (h.ray_mem hr)) (h.freeO u ⟨h1, h2⟩)
  · rintro rfl
    exact ⟨1, mem1, (h.fi _).trans h.r1.symm⟩

theorem con_ray {r : ℝ} (hr : r ∈ Icc r₀ 1) : (C σ).run (χ₂ r) ∈ C.contacts ↔ r = 1 := by
  rw [con_iff σ, h.runR hr, h.eqO, h.ray_other hr]
  exact and_iff_right (h.runR hr ▸ run_mem _ (h.t2.mem hr))

theorem con_old {t : ℝ} (ht : t ∈ Icc 0 τ) : (C σ).run (χ₁ t) ∈ C.contacts ↔ (A σ).run t ∈ A.contacts := by
  rw [con_iff σ, con_iff (Z := A) σ, h.runA ht, h.eqO]
  exact and_congr_left fun _ => ⟨fun _ => run_mem _ (h.tau_mem ht), fun _ => h.runA ht ▸ run_mem _ (h.t1.mem ht)⟩

/-- Every time of the new walk. -/
theorem times {t : ℝ} (ht : t ∈ I) : (∃ r ∈ Icc 0 τ, χ₁ r = t) ∨ ∃ r ∈ Icc r₀ 1, χ₂ r = t :=
  (le_total t m).imp (fun h1 => h.t1.surj ⟨ht.1, h1⟩) fun h1 => h.t2.surj ⟨h1, ht.2⟩

theorem simpleC : ∀ s, (C s).Simple := both σ h.simple (h.eqO ▸ h.weak.simple _)

theorem last_contact : ∃ l ∈ Ico 0 τ, (A σ).run l ∈ A.contacts ∧ ∀ r ∈ Ioc l τ, (A σ).run r ∉ A.contacts := by
  have hcl : IsClosed A.contacts := (N9_8.isClosed_trace _).inter (N9_8.isClosed_trace _)
  have hK : IsCompact (Icc 0 τ ∩ (A σ).run ⁻¹' A.contacts) := isCompact_Icc.inter_right (hcl.preimage (N17_2Window.continuous_run _))
  obtain ⟨l, ⟨hl, hlc⟩, hmax⟩ := hK.exists_isGreatest ⟨0, h.t1.mL, h.weak.start_con⟩
  have hτ : (A σ).run τ ∉ A.contacts := fun h1 => by
    have h2 := ((con_iff σ _).1 h1).2
    have h3 : (A σ).run τ = R.run r₀ := by
      rw [← h.runA h.t1.mR, ← h.runR h.t2.mL, h.t1.right, h.t2.left]
    rw [h3, h.ray_other h.t2.mL] at h2
    exact h.t2.lt.ne h2
  refine ⟨l, ⟨hl.1, hl.2.lt_of_ne fun e => hτ (e ▸ hlc)⟩, hlc, fun r hr h1 => hr.1.not_ge (hmax ⟨⟨hl.1.trans hr.1.le, hr.2⟩, h1⟩)⟩

end Dome

/-- The region after the last contact. -/
structure Region' (σ : Side) (A C : BankPair) (l o l' : ℝ) (U V : Region) (f : SphereMap) : Prop where
  loop : Loop ((C σ).part l' 1) ((C σ.opp).part o 1)
  hl : l' ∈ Ico (0 : ℝ) 1
  ho : o ∈ Ico (0 : ℝ) 1
  meet : (C σ).run l' = (C σ.opp).run o
  regU : IsRegion U
  regV : IsRegion V
  dis : Disjoint U V
  un : U ∪ V = ((C σ).run '' Icc l' 1 ∪ (C σ.opp).run '' Icc o 1)ᶜ
  south : lower ⊆ V
  half : U ⊆ half
  frU : frontier U = (C σ).run '' Icc l' 1 ∪ (C σ.opp).run '' Icc o 1
  chart : StripChart f U ((C σ).run l') pole
  bankS : bank f σ = (C σ).run '' Ioo l' 1
  bankO : bank f σ.opp = (C σ.opp).run '' Ioo o 1

namespace Dome

variable {σ : Side} {A C : BankPair} {R : Curve} {r₀ τ m : ℝ} {χ₁ χ₂ : ℝ → ℝ} (h : Dome σ A C R r₀ τ m χ₁ χ₂)
include h

/-- **The region.** -/
theorem exists_region {l : ℝ} (hl : l ∈ Ico 0 τ) (hlc : (A σ).run l ∈ A.contacts) (hlast : ∀ r ∈ Ioc l τ, (A σ).run r ∉ A.contacts) :
    ∃ o U V f, Region' σ A C l o (χ₁ l) U V f ∧ (∀ u ∈ Ioo o 1, (C σ.opp).run u ∉ C.contacts) ∧ ∀ t ∈ Ioo (χ₁ l) 1, (C σ).run t ∉ C.contacts := by
  have hlI : l ∈ Icc 0 τ := ⟨hl.1, hl.2.le⟩
  obtain ⟨o, ho, eo⟩ := ((con_iff σ _).1 hlc).2
  have hl'm : χ₁ l < m := h.t1.right ▸ h.t1.mono hlI h.t1.mR hl.2
  have hm1 : m < 1 := h.t2.lt'
  have hl'1 : χ₁ l < 1 := hl'm.trans hm1
  have hl'0 : 0 ≤ χ₁ l := (h.t1.mem hlI).1
  have hs := h.simpleC
  have sA := h.weak.simple
  have ho1 : o < 1 := ho.2.lt_of_ne fun e => by
    rw [e] at eo
    have h1 : (A σ).run l = (A σ).run 1 := eo.symm.trans ((h.fi _).trans (h.fi _).symm)
    have := sA σ (h.tau_mem hlI) mem1 h1
    linarith [hl.2, h.t1.hv.2]
  have hmeet : (C σ).run (χ₁ l) = (C σ.opp).run o := by rw [h.runA hlI, h.runO, eo]
  have freeS : ∀ t ∈ Ioo (χ₁ l) 1, (C σ).run t ∉ C.contacts := fun t ht => by
    rcases h.times ⟨hl'0.trans ht.1.le, ht.2.le⟩ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · rw [h.con_old hr]; exact hlast r ⟨(h.t1.lt_iff hlI hr).1 ht.1, hr.2⟩
    · rw [h.con_ray hr]; intro e; rw [e, h.t2.right] at ht; exact lt_irrefl _ ht.2
  have freeO : ∀ u ∈ Ioo o 1, (C σ.opp).run u ∉ C.contacts := fun u hu hc => by
    have huI : u ∈ I := ⟨ho.1.trans hu.1.le, hu.2.le⟩
    obtain ⟨t, ht, e⟩ := ((con_iff σ _).1 hc).1
    rcases h.times ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have hrc : (A σ).run r ∈ A.contacts := by rw [← h.con_old hr, e]; exact hc
      have hrl : r ≤ l := not_lt.1 fun h1 => hlast r ⟨h1, hr.2⟩ hrc
      have p1 : (A σ).precedes ((A σ).run r) ((A σ).run l) := (prec_iff (sA σ) (h.tau_mem hr) (h.tau_mem hlI)).2 hrl
      have p2 := h.weak.side hrc hlc (r := σ.opp) p1
      rw [h.runA hr, h.runO] at e
      rw [e, ← eo, prec_iff (sA _) huI ho] at p2
      exact p2.not_gt hu.1
    · have h1 : (C σ).run (χ₂ r) ∈ C.contacts := e ▸ hc
      rw [h.con_ray hr] at h1
      rw [h.runR hr, h1, h.runO] at e
      have : (A σ.opp).run u = (A σ.opp).run 1 := e.symm.trans (h.r1.trans (h.fi _).symm)
      exact hu.2.ne (sA _ huI mem1 this)
  obtain ⟨ψ, P⟩ := Trk.of_part h.simple (h.t1.mem hlI) mem1 hl'1
  obtain ⟨ψ', P'⟩ := Trk.of_part (hs σ.opp) ho mem1 ho1
  have tr : ∀ {c d : Curve} {u v : ℝ} {ψ : ℝ → ℝ}, Trk id c u v d 0 1 ψ → d.trace = c.run '' Icc u v ∧ d.openTrace = c.run '' Ioo u v := fun P => by
    have a := P.imageC; have b := P.image
    rw [image_id] at a b; exact ⟨a, b⟩
  obtain ⟨ta, oa⟩ := tr P
  obtain ⟨tb, ob⟩ := tr P'
  have endC : ∀ s, (C s).run 1 = pole := both σ (by
    have := h.runR h.t2.mR
    rw [h.t2.right] at this; exact this.trans h.r1) (by rw [h.runO]; exact h.fi _)
  have hloop : Loop ((C σ).part (χ₁ l) 1) ((C σ.opp).part o 1) := by
    refine ⟨N4_5B.simple_part h.simple hl'0 hl'1 le_rfl, N4_5B.simple_part (hs _) ho.1 ho1 le_rfl, ?_, ?_, ?_⟩
    · rw [N60_4Fin.part_start, N60_4Fin.part_start, hmeet]
    · rw [N60_4Fin.part_finish, N60_4Fin.part_finish, endC, endC]
    · rw [oa, ob, disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
      exact freeS t ht ((con_iff σ _).2 ⟨run_mem _ ⟨hl'0.trans ht.1.le, ht.2.le⟩, e ▸ run_mem _ ⟨ho.1.trans hu.1.le, hu.2.le⟩⟩)
  have subA : ∀ s, (A s).trace ⊆ closure half := fun s x hx => h.sub (Or.inr (rim_of hx))
  have subC : ∀ s, (C s).trace ⊆ closure half := both σ (by
    rintro _ ⟨t, ht, rfl⟩
    rcases h.times ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · rw [h.runA hr]; exact subA _ (run_mem _ (h.tau_mem hr))
    · rw [h.runR hr]; exact frontier_subset_closure (h.ray_front (run_mem _ (h.ray_mem hr)))) (h.eqO ▸ subA _)
  have Ja : ((C σ).part (χ₁ l) 1).trace ⊆ closure half := by
    rw [ta]; rintro _ ⟨t, ht, rfl⟩; exact subC _ (run_mem _ ⟨hl'0.trans ht.1, ht.2⟩)
  have Jb : ((C σ.opp).part o 1).trace ⊆ closure half := by
    rw [tb]; rintro _ ⟨t, ht, rfl⟩; exact subC _ (run_mem _ ⟨ho.1.trans ht.1, ht.2⟩)
  obtain ⟨U, V, hU, hV, hd, hsV, hun⟩ := two_sides hloop (fun h1 => south_out (Ja h1)) (fun h1 => south_out (Jb h1))
  have hlow : lower ⊆ V := by
    refine lower_conn.subset_right_of_subset_union hU.1 hV.1 hd ?_ ⟨_, south_lower, hsV⟩
    rw [hun]; exact fun x hx h1 => disjoint_left.1 lower_off hx (h1.elim (fun h2 => Ja h2) fun h2 => Jb h2)
  have hpJ : pole ∈ ((C σ).part (χ₁ l) 1).trace := by rw [ta]; exact ⟨1, ⟨hl'1.le, le_rfl⟩, endC _⟩
  have hoffU : Disjoint U (((C σ).part (χ₁ l) 1).trace ∪ ((C σ.opp).part o 1).trace) :=
    disjoint_left.2 fun x hx h1 => by
      have h2 : x ∈ U ∪ V := Or.inl hx
      rw [hun] at h2; exact h2 h1
  have hUh : U ⊆ half := in_half hU.1 (hd.mono_right hlow) fun h1 => disjoint_left.1 hoffU h1 (Or.inl hpJ)
  have hsU : north (-1) ∉ U := fun h1 => south_out (subset_closure (hUh h1))
  obtain ⟨hfr, f, hf, hb⟩ := strip_sides hloop hU (side_front hU.1 hV.1 hd hun) hoffU hsU (fun h1 => south_out (Ja h1)) (fun h1 => south_out (Jb h1))
  rw [N60_4Fin.part_start, N60_4Fin.part_finish, endC] at hf
  -- the side
  obtain ⟨κ, K⟩ := Trk.of_part h.simple (h.t1.mem hlI) mem1 hl'1
  have hsub : ∃ r₁ r₂ χ, Trk id R r₁ r₂ ((C σ).part (χ₁ l) 1) (χ r₁) (χ r₂) χ ∧ 0 < r₁ ∧ r₂ < 1 ∧ 0 < χ r₁ ∧ χ r₂ < 1 := by
    have h1 : (2 * r₀ + 1) / 3 ∈ Icc r₀ 1 := ⟨by linarith [h.t2.lt], by linarith [h.t2.lt]⟩
    have h2 : (r₀ + 2) / 3 ∈ Icc r₀ 1 := ⟨by linarith [h.t2.lt], by linarith [h.t2.lt]⟩
    have T := h.t2.sub h1 h2 (by linarith [h.t2.lt])
    have m1 := h.t2.maps h1
    have m2 := h.t2.maps h2
    have T' := T.comp (K.sub (x := χ₂ ((2 * r₀ + 1) / 3)) (y := χ₂ ((r₀ + 2) / 3)) ⟨hl'm.le.trans m1.1, m1.2⟩ ⟨hl'm.le.trans m2.1, m2.2⟩ T.lt')
    refine ⟨_, _, κ ∘ χ₂, T', by linarith [h.hr], by linarith [h.t2.lt], ?_, ?_⟩
    · exact (K.mapsO ⟨hl'm.trans_le m1.1, T.lt'.trans_le m2.2⟩).1
    · refine (K.mapsO ⟨hl'm.trans_le m2.1, ?_⟩).2
      have := h.t2.mono h2 h.t2.mR (by linarith [h.t2.lt])
      rwa [h.t2.right] at this
  obtain ⟨r₁, r₂, χ, T, k1, k2, k3, k4⟩ := hsub
  obtain ⟨χ', T'⟩ := T.inv
  have hbank : ∀ s, bank f s = ((C σ).part (χ₁ l) 1).openTrace → s = σ := fun s hs' =>
    side_agree hloop.sa h.rs (f := f) (h := id) (by rw [N60_4Fin.part_start, N60_4Fin.part_finish, endC]; exact hf) hs'
      (by rw [h.r0, h.r1]; exact half_chart.1) (by rw [half_chart.2, h.ray]) hUh pole_not_half T' k3 k4 k1 k2
  have hbb : bank f σ = ((C σ).part (χ₁ l) 1).openTrace ∧ bank f σ.opp = ((C σ.opp).part o 1).openTrace := by
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hbank _ h1; subst this; exact ⟨h1, h2⟩
    · have := hbank _ h2; subst this; exact ⟨h2, h1⟩
  refine ⟨o, U, V, f, ⟨hloop, ⟨hl'0, hl'1⟩, ⟨ho.1, ho1⟩, hmeet, hU, hV, hd, ?_, hlow, hUh, ?_, hf, ?_, ?_⟩, freeO, freeS⟩
  · rw [hun, ta, tb]
  · rw [hfr, ta, tb]
  · rw [hbb.1, oa]
  · rw [hbb.2, ob]

end Dome

end IGBlueprint.Lib.N64_5Fin
