import IGBlueprint.Lib.ArcRay
import IGBlueprint.Lib.N30_1ArcSphereChart
import IGBlueprint.Lib.N30_1ArcFrontier
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N24_3FinClock
import IGBlueprint.Lib.N24_5RayCore

/-! # A simple arc from 0: its hulls, the accesses and the driver

Pieces 1, 2 and 9 of the statement file. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.ArcRay
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.N24_3Fin (Hull capOf ext Trans DiskStep Fam)

variable {α : ℝ → ℂ}

/-! ## Piece 1: the arcs are hulls -/

theorem reparam (h : Arc α) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ContinuousOn (fun x => α (u * x)) (Icc 0 1) ∧ InjOn (fun x => α (u * x)) (Icc 0 1) ∧
      (fun x => α (u * x)) '' Icc 0 1 = Kp α u := by
  have hm : MapsTo (fun x => u * x) (Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx =>
    ⟨mul_nonneg hu.1.le hx.1, le_trans (mul_le_of_le_one_right hu.1.le hx.2) hu.2⟩
  refine ⟨h.cont.comp (continuous_const.mul continuous_id).continuousOn hm,
    fun x hx y hy e => ?_, ?_⟩
  · exact mul_left_cancel₀ hu.1.ne' (h.inj (hm hx) (hm hy) e)
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨u * x, ⟨mul_nonneg hu.1.le hx.1, mul_le_of_le_one_right hu.1.le hx.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / u, ⟨div_nonneg ht.1 hu.1.le, (div_le_one hu.1).2 ht.2⟩, ?_⟩
      show α (u * (t / u)) = α t
      rw [mul_div_cancel₀ _ hu.1.ne']

theorem hulls : Hulls := by
  intro α h u hu
  obtain ⟨hc, hi, he⟩ := reparam h hu
  have hsub : Icc (0 : ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hu.2
  have hK : Hull (Kp α u) :=
    { comp := isCompact_Icc.image_of_continuousOn (h.cont.mono hsub)
      zero := ⟨0, ⟨le_rfl, hu.1.le⟩, h.zero⟩
      conn := (isConnected_Icc hu.1.le).image _ (h.cont.mono hsub)
      nontriv := by
        refine ⟨0, ⟨0, ⟨le_rfl, hu.1.le⟩, h.zero⟩, α u, ⟨u, ⟨hu.1.le, le_rfl⟩, rfl⟩, fun e => ?_⟩
        exact hu.1.ne (h.inj ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2⟩ (h.zero.trans e))
      lc := by rw [← he]; exact N30_1AttachedChart.locConn_arc hc hi }
  refine ⟨hK, ?_⟩
  have hconn : IsConnected (pt '' Kp α u)ᶜ := by
    rw [← he]; exact N30_1ArcSphereChart.isConnected_sphere_compl_arc hc hi
  have e : unboundedComp (Kp α u) = (pt '' Kp α u)ᶜ :=
    hconn.isPreconnected.connectedComponentIn (fun ⟨z, _, h0⟩ => OnePoint.coe_ne_infty z h0)
  have hpt : Function.Injective pt := OnePoint.coe_injective
  show pt ⁻¹' unboundedComp (Kp α u) = (Kp α u)ᶜ
  rw [e, preimage_compl, hpt.preimage_image]

/-! ## Piece 2: one access at each end -/

theorem one_access (h : Arc α) (h1 : Hulls) {u t : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc 0 u)
    (hI : IsConnected (Icc (0 : ℝ) u \ {t})) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ N24_3Fin.F (Kp α u) z = α t ∧
      ∀ w : ℂ, ‖w‖ = 1 → N24_3Fin.F (Kp α u) w = α t → w = z := by
  obtain ⟨hK, -⟩ := h1 α h u hu
  obtain ⟨hc, hi, he⟩ := reparam h hu
  have hsub : Icc (0 : ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hu.2
  have hpt : Function.Injective pt := OnePoint.coe_injective
  have htK : α t ∈ Kp α u := ⟨t, ht, rfl⟩
  have hf := hK.spec.1
  have hconn : IsConnected (pt '' Kp α u)ᶜ := by
    rw [← he]; exact N30_1ArcSphereChart.isConnected_sphere_compl_arc hc hi
  have e : unboundedComp (Kp α u) = (pt '' Kp α u)ᶜ :=
    hconn.isPreconnected.connectedComponentIn (fun ⟨z, _, h0⟩ => OnePoint.coe_ne_infty z h0)
  have hint : interior (Kp α u) = ∅ := by
    rw [← he]; exact N30_1ArcFrontier.interior_arc_eq_empty hc hi
  have hcl : pt (α t) ∈ closure (unboundedComp (Kp α u)) := by
    have h2 : α t ∈ closure (Kp α u)ᶜ := by rw [closure_compl, hint]; simp
    have h3 : MapsTo pt (Kp α u)ᶜ (unboundedComp (Kp α u)) := by
      intro z hz
      rw [e]
      rintro ⟨y, hy, hye⟩
      exact hz (hpt hye ▸ hy)
    exact map_mem_closure OnePoint.continuous_coe h2 h3
  have hnot : pt (α t) ∉ unboundedComp (Kp α u) := by
    rw [e]; exact fun h0 => h0 ⟨_, htK, rfl⟩
  obtain ⟨z, hz, hfz⟩ := N24_5Ray.exists_access hf hcl hnot
  have hz1 : ‖z‖ = 1 := by
    have hz' : z ∈ frontier (ball (0 : ℂ) 1) := hz
    rwa [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz'
  have hne : ∀ w : ℂ, ‖w‖ = 1 → w ≠ 0 := fun w hw h0 => by
    rw [h0, norm_zero] at hw; exact zero_ne_one hw
  have hF : N24_3Fin.F (Kp α u) z = α t := by
    have := hK.mapOf_eq hz1.le (hne z hz1)
    rw [hfz] at this
    exact (hpt this).symm
  refine ⟨z, hz1, hF, fun w hw hFw => ?_⟩
  have hfw : N24_3Fin.mapOf (Kp α u) (pt w) = pt (α t) := by
    rw [hK.mapOf_eq hw.le (hne w hw), hFw]
  have hA : IsConnected (pt '' Kp α u \ {pt (α t)}) := by
    have e2 : pt '' Kp α u \ {pt (α t)} = pt '' (α '' (Icc 0 u \ {t})) := by
      ext p
      constructor
      · rintro ⟨⟨y, ⟨s, hs, rfl⟩, rfl⟩, hp⟩
        refine ⟨_, ⟨s, ⟨hs, fun hst => hp ?_⟩, rfl⟩, rfl⟩
        rw [mem_singleton_iff] at hst ⊢
        rw [hst]
      · rintro ⟨y, ⟨s, ⟨hs, hst⟩, rfl⟩, rfl⟩
        refine ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, fun hp => hst ?_⟩
        exact h.inj (hsub hs) (hsub ht) (hpt hp)
    rw [e2]
    exact (hI.image α (h.cont.mono (sdiff_subset.trans hsub))).image pt
      OnePoint.continuous_coe.continuousOn
  have hle := SectorSeparation.accesses_le hK.isClosed_pt N24_3Fin.Hull.ext_isComp hf (pt (α t))
    (by rw [N15_3Acc.componentsOf_eq hA]; exact finite_singleton _)
  rw [N15_3Acc.componentsOf_eq hA, encard_singleton] at hle
  have hsubs := Set.encard_le_one_iff_subsingleton.1 hle
  have hmem : ∀ v : ℂ, ‖v‖ = 1 → N24_3Fin.mapOf (Kp α u) (pt v) = pt (α t) →
      pt v ∈ accesses (N24_3Fin.mapOf (Kp α u)) (pt (α t)) := fun v hv hfv =>
    ⟨⟨v, mem_sphere_zero_iff_norm.2 hv, rfl⟩, hfv⟩
  exact hpt (hsubs (hmem w hw hfw) (hmem z hz1 hfz))

theorem accesses (h1 : Hulls) : Accesses := by
  intro α h
  have A : ∀ u ∈ Ioc (0 : ℝ) 1, ∃ z : ℂ, ‖z‖ = 1 ∧ N24_3Fin.F (Kp α u) z = α u ∧
      ∀ w : ℂ, ‖w‖ = 1 → N24_3Fin.F (Kp α u) w = α u → w = z := fun u hu => by
    refine one_access h h1 hu ⟨hu.1.le, le_rfl⟩ ?_
    rw [Icc_sdiff_right]
    exact isConnected_Ico hu.1
  have B : ∀ u ∈ Ioc (0 : ℝ) 1, ∃ z : ℂ, ‖z‖ = 1 ∧ N24_3Fin.F (Kp α u) z = 0 ∧
      ∀ w : ℂ, ‖w‖ = 1 → N24_3Fin.F (Kp α u) w = 0 → w = z := fun u hu => by
    rw [← h.zero]
    refine one_access h h1 hu ⟨le_rfl, hu.1.le⟩ ?_
    rw [Icc_sdiff_left]
    exact isConnected_Ioc hu.1
  choose! x hx using A
  choose! y hy using B
  exact ⟨x, y, ⟨fun u hu => (hx u hu).1, fun u hu => (hx u hu).2.1, fun u hu => (hx u hu).2.2,
    fun u hu => (hy u hu).1, fun u hu => (hy u hu).2.1, fun u hu => (hy u hu).2.2⟩⟩

/-! ## Piece 9: the driver -/

/-- The step from `s` to `t` in clock time moves little and opens only points near the tip
at `t`. -/
def Good (P : ℝ → ℝ → ℂ → ℂ) (u : ℝ → ℝ) (x : ℝ → ℂ) (ε s t : ℝ) : Prop :=
  (∀ z : ℂ, ‖z‖ ≤ 1 → ‖P (u s) (u t) z - z‖ ≤ 12 * ε) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖P (u s) (u t) z‖ < 1 → ‖z - x (u t)‖ < ε

section Drive

variable {x y : ℝ → ℂ} {P : ℝ → ℝ → ℂ → ℂ} {T : ℝ} {u : ℝ → ℝ}
variable (h1 : Hulls) (h : Arc α) (ha : Access α x y) (hP : Steps α P) (hu : Clock α T u)
include h1 h ha hP hu

omit h1 h ha in
theorem step_trans {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    Trans (Kp α (u s)) (Kp α (u t)) (P (u s) (u t)) :=
  hP.trans _ _ (hu.mem s (hst.trans ht)).1 (hu.strict.monotoneOn (hst.trans ht) ht hst)
    (hu.mem t ht).2

omit ha in
theorem step_disk {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : DiskStep (P (u s) (u t)) (t - s) := by
  have := (step_trans hP hu hst ht).diskStep (h1 α h _ (hu.mem s (hst.trans ht))).1
    (h1 α h _ (hu.mem t ht)).1
  rwa [hu.cap t ht, hu.cap s (hst.trans ht)] at this

theorem good_of {s t ε : ℝ} (hst : s ≤ t) (ht : t ≤ T) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hd : t - s ≤ ε ^ 2)
    (ho : ∀ z : ℂ, ‖z‖ = 1 → ‖P (u s) (u t) z‖ < 1 → ‖z - x (u t)‖ < ε)
    (h8 : NearId) : Good P u x ε s t :=
  ⟨h8 _ (t - s) ε (x (u t)) (step_disk h1 h hP hu hst ht)
    (hP.inj _ _ (hu.mem s (hst.trans ht)).1 (hu.strict.monotoneOn (hst.trans ht) ht hst)
      (hu.mem t ht).2)
    (ha.tip_norm _ (hu.mem t ht)) hε hε1 hd ho, ho⟩

theorem good_left (h6 : SmallLeft) (h8 : NearId) {t ε : ℝ} (ht : t ≤ T) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) :
    ∃ δ > 0, ∀ s ≤ t, t - s < δ → Good P u x ε s t := by
  obtain ⟨δ₁, hδ₁, H⟩ := h6 α x y P h ha hP (u t) (hu.mem t ht) ε hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousWithinAt_iff.1 (hu.cont t ht) δ₁ hδ₁
  refine ⟨min δ₂ (ε ^ 2), lt_min hδ₂ (pow_pos hε 2), fun s hs hd => ?_⟩
  have hsT : s ≤ T := hs.trans ht
  refine good_of h1 h ha hP hu hs ht hε hε1 (hd.le.trans (min_le_right _ _)) ?_ h8
  have h2 : dist (u s) (u t) < δ₁ := H₂ hsT (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs)]
    exact hd.trans_le (min_le_left _ _))
  rw [Real.dist_eq, abs_lt] at h2
  exact H (u s) (hu.mem s hsT).1 (hu.strict.monotoneOn hsT ht hs) (by linarith [h2.1])

theorem good_right (h7 : SmallRight) (h8 : NearId) {s ε : ℝ} (hs : s < T) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) :
    ∃ δ > 0, ∀ t, s ≤ t → t ≤ T → t - s < δ → Good P u x ε s t := by
  have hus : u s ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hu.mem s hs.le).1, hu.last ▸ hu.strict hs.le (le_refl T) hs⟩
  obtain ⟨δ₁, hδ₁, H⟩ := h7 α x y P h ha hP (u s) hus ε hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousWithinAt_iff.1 (hu.cont s hs.le) δ₁ hδ₁
  refine ⟨min δ₂ (ε ^ 2), lt_min hδ₂ (pow_pos hε 2), fun t hst ht hd => ?_⟩
  refine good_of h1 h ha hP hu hst ht hε hε1 (hd.le.trans (min_le_right _ _))
    (fun z hz hPz => ?_) h8
  have hle := hu.strict.monotoneOn hs.le ht hst
  have h2 : dist (u t) (u s) < δ₁ := H₂ ht (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
    exact hd.trans_le (min_le_left _ _))
  rw [Real.dist_eq, abs_lt] at h2
  obtain ⟨r, hr, -⟩ := (hP.opened _ _ hus.1 hle (hu.mem t ht).2 z hz).1 hPz
  have hlt : u s < u t := hr.1.trans_le hr.2
  have hxt : ‖P (u s) (u t) (x (u t))‖ < 1 := by
    refine (hP.opened _ _ hus.1 hle (hu.mem t ht).2 _ (ha.tip_norm _ (hu.mem t ht))).2 ?_
    rw [ha.tip _ (hu.mem t ht)]
    exact ⟨u t, ⟨hlt, le_rfl⟩, rfl⟩
  exact H (u t) hle (hu.mem t ht).2 (by linarith [h2.2])
    z (x (u t)) hz (ha.tip_norm _ (hu.mem t ht)) hPz hxt

omit h1 in
/-- The tips at the two ends of a good step are close: an end of the opened arc goes to the
older tip. -/
theorem tip_close (h3 : OpenedArc) {s t ε : ℝ} (hst : s < t) (ht : t ≤ T) (g : Good P u x ε s t) :
    ‖x (u s) - x (u t)‖ ≤ 13 * ε := by
  have hsT : s ≤ T := hst.le.trans ht
  have hlt : u s < u t := hu.strict hsT ht hst
  have hs0 := (hu.mem s hsT).1
  have ht1 := (hu.mem t ht).2
  obtain ⟨a, b, hab, hb, hFa, -, hiff⟩ := h3 α h (u s) (u t) hs0 hlt ht1
  have hcis : ∀ θ : ℝ, ‖cis θ‖ = 1 := fun θ => N24_3Fin.norm_cis' θ
  have tr := step_trans hP hu hst.le ht
  have hw := hcis a
  have hw0 : cis a ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; exact zero_ne_one hw
  have hnot : ¬‖P (u s) (u t) (cis a)‖ < 1 := by
    rw [hP.opened _ _ hs0 hlt.le ht1 _ hw, hFa]
    rintro ⟨r, hr, hre⟩
    have := h.inj ⟨(hs0.trans hr.1).le, hr.2.trans ht1⟩ ⟨hs0.le, (hu.mem s hsT).2⟩ hre
    exact hr.1.ne' this
  have hP1 : ‖P (u s) (u t) (cis a)‖ = 1 := le_antisymm (tr.le hw.le) (not_lt.1 hnot)
  have hPx : P (u s) (u t) (cis a) = x (u s) :=
    ha.tip_only _ (hu.mem s hsT) _ hP1 (by rw [tr.rel _ hw.le hw0, hFa])
  have hnear : ‖cis a - x (u t)‖ ≤ ε := by
    have hcont : Continuous fun θ : ℝ => ‖cis θ - x (u t)‖ := by
      unfold cis; fun_prop
    have hsub : Ioo a b ⊆ {θ | ‖cis θ - x (u t)‖ ≤ ε} := fun θ hθ => by
      refine (g.2 _ (hcis θ) ?_).le
      refine (hP.opened _ _ hs0 hlt.le ht1 _ (hcis θ)).2 ((hiff θ ?_).2 hθ)
      exact ⟨hθ.1.le, (hθ.2.trans hb).le⟩
    have h2 := closure_minimal hsub (isClosed_le hcont continuous_const)
    rw [closure_Ioo hab.ne] at h2
    exact h2 ⟨le_rfl, hab.le⟩
  have h2 := g.1 (cis a) hw.le
  rw [hPx] at h2
  calc ‖x (u s) - x (u t)‖ = ‖(x (u s) - cis a) + (cis a - x (u t))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x (u s) - cis a‖ + ‖cis a - x (u t)‖ := norm_add_le _ _
    _ ≤ 12 * ε + ε := add_le_add h2 hnear
    _ = 13 * ε := by ring

theorem tip_cont (h3 : OpenedArc) (h6 : SmallLeft) (h7 : SmallRight) (h8 : NearId) :
    ContinuousOn (fun s => x (u s)) (Iic T) := by
  intro s₀ hs₀
  refine Metric.continuousWithinAt_iff.2 fun η hη => ?_
  set ε := min (η / 14) (1 / 100) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 100 := min_le_right _ _
  have hεη : 13 * ε < η := by
    have : ε ≤ η / 14 := min_le_left _ _
    linarith
  obtain ⟨δ, hδ, HL⟩ := good_left h1 h ha hP hu h6 h8 hs₀ hε hε1
  have HR : ∃ δ' > 0, ∀ t, s₀ < t → t ≤ T → t - s₀ < δ' → Good P u x ε s₀ t := by
    rcases (show s₀ ≤ T from hs₀).lt_or_eq with hlt | he
    · obtain ⟨δ', hδ', H⟩ := good_right h1 h ha hP hu h7 h8 hlt hε hε1
      exact ⟨δ', hδ', fun t h1t ht hd => H t h1t.le ht hd⟩
    · exact ⟨1, one_pos, fun t h1t ht _ => absurd (h1t.trans_le ht) (by rw [he]; exact lt_irrefl _)⟩
  obtain ⟨δ', hδ', HR⟩ := HR
  refine ⟨min δ δ', lt_min hδ hδ', fun s hs hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd
  rw [dist_eq_norm]
  show ‖x (u s) - x (u s₀)‖ < η
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · exact (tip_close h ha hP hu h3 hlt hs₀
      (HL s hlt.le (by linarith [min_le_left δ δ', hd.1]))).trans_lt hεη
  · simpa using hη
  · rw [norm_sub_rev]
    exact (tip_close h ha hP hu h3 hgt hs
      (HR s hgt hs (by linarith [min_le_right δ δ', hd.2]))).trans_lt hεη

theorem step_cts (h6 : SmallLeft) (h7 : SmallRight) (h8 : NearId) {r : ℝ} (hr : r ≤ T) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : ContinuousOn (fun q => P (u q) (u r) w) (Iic r) := by
  intro q₀ hq₀
  have hq₀r : q₀ ≤ r := hq₀
  have hq₀T : q₀ ≤ T := hq₀r.trans hr
  refine Metric.continuousWithinAt_iff.2 fun η hη => ?_
  set ε := min (η / 13) (1 / 100) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 100 := min_le_right _ _
  have hεη : 12 * ε < η := by
    have : ε ≤ η / 13 := min_le_left _ _
    linarith
  have comp : ∀ a b c : ℝ, a ≤ b → b ≤ c → c ≤ T → 
      P (u a) (u c) w = P (u a) (u b) (P (u b) (u c) w) := by
    intro a b c hab hbc hc
    have t₁ := step_trans hP hu hab (hbc.trans hc)
    have t₂ := step_trans hP hu hbc hc
    have t := step_trans hP hu (hab.trans hbc) hc
    exact t.unique (h1 α h _ (hu.mem a (hab.trans (hbc.trans hc)))).1 (t₁.comp t₂) hw
  obtain ⟨δ, hδ, HL⟩ := good_left h1 h ha hP hu h6 h8 hq₀T hε hε1
  have HR : ∃ δ' > 0, ∀ q, q₀ < q → q ≤ T → q - q₀ < δ' → Good P u x ε q₀ q := by
    rcases hq₀T.lt_or_eq with hlt | he
    · obtain ⟨δ', hδ', H⟩ := good_right h1 h ha hP hu h7 h8 hlt hε hε1
      exact ⟨δ', hδ', fun q h1q hq hd => H q h1q.le hq hd⟩
    · exact ⟨1, one_pos, fun q h1q hq _ => absurd (h1q.trans_le hq) (by rw [he]; exact lt_irrefl _)⟩
  obtain ⟨δ', hδ', HR⟩ := HR
  refine ⟨min δ δ', lt_min hδ hδ', fun q hq hd => ?_⟩
  have hqr : q ≤ r := hq
  rw [Real.dist_eq, abs_lt] at hd
  rw [dist_eq_norm]
  show ‖P (u q) (u r) w - P (u q₀) (u r) w‖ < η
  rcases lt_trichotomy q q₀ with hlt | rfl | hgt
  · rw [comp q q₀ r hlt.le hq₀r hr]
    have hz := (step_trans hP hu hq₀r hr).le hw
    exact ((HL q hlt.le (by linarith [min_le_left δ δ', hd.1])).1 _ hz).trans_lt hεη
  · simpa using hη
  · rw [comp q₀ q r hgt.le hqr hr, norm_sub_rev]
    have hz := (step_trans hP hu hqr hr).le hw
    exact ((HR q hgt (hqr.trans hr) (by linarith [min_le_right δ δ', hd.2])).1 _ hz).trans_lt hεη

end Drive

/-- A continuous function on a half line with values in the unit circle has a continuous angle. -/
private theorem exists_angle {T : ℝ} {g : ℝ → ℂ} (hg : ContinuousOn g (Iic T)) (hn : ∀ s ≤ T, ‖g s‖ = 1) :
    ∃ W : ℝ → ℝ, Continuous W ∧ ∀ s ≤ T, cis (W s) = g s := by
  have hm : ∀ s : ℝ, g (min s T) ∈ sphere (0 : ℂ) 1 := fun s =>
    mem_sphere_zero_iff_norm.2 (hn _ (min_le_right _ _))
  have hc : Continuous fun s => g (min s T) :=
    hg.comp_continuous (continuous_id.min continuous_const) fun s => mem_Iic.2 (min_le_right _ _)
  let f : C(ℝ, Circle) := ⟨fun s => ⟨g (min s T), hm s⟩, hc.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.arg (f 0 : ℂ)) (Circle.exp_arg _)
  refine ⟨F, F.continuous, fun s hs => ?_⟩
  have h : ((Circle.exp (F s) : Circle) : ℂ) = g (min s T) :=
    congrArg (fun z : Circle => (z : ℂ)) (congrFun hF s)
  simpa [cis, Circle.coe_exp, min_eq_left hs] using h

theorem drive (h1 : Hulls) (h3 : OpenedArc) (h6 : SmallLeft) (h7 : SmallRight) (h8 : NearId) :
    Drive := by
  intro α x y P T u h ha hP hu
  obtain ⟨W, hWc, hW⟩ := exists_angle (tip_cont h1 h ha hP hu h3 h6 h7 h8)
    (fun s hs => ha.tip_norm _ (hu.mem s hs))
  refine ⟨W, ⟨hWc.continuousOn, hW⟩, fun s hs => ?_⟩
  have hle : ∀ {a}, a ≤ T - s → s + a ≤ T := fun ha' => by linarith
  refine ⟨?_, ?_, ?_, ?_, (hWc.comp (continuous_const.add continuous_id)).continuousOn, ?_⟩
  · intro a b _ hab hb
    have := step_disk h1 h hP hu (show s + a ≤ s + b by linarith) (hle hb)
    rwa [add_sub_add_left_eq_sub] at this
  · intro b _ hb w hw
    have t := step_trans hP hu (le_refl (s + b)) (hle hb)
    exact t.unique (h1 α h _ (hu.mem _ (hle hb))).1 (N24_3Fin.Trans.refl _) hw
  · intro a b c _ hab hbc hc w hw
    have hbT : s + b ≤ T := hle (hbc.trans hc)
    have t₁ := step_trans hP hu (show s + a ≤ s + b by linarith) hbT
    have t₂ := step_trans hP hu (show s + b ≤ s + c by linarith) (hle hc)
    have t := step_trans hP hu (show s + a ≤ s + c by linarith) (hle hc)
    exact t.unique (h1 α h _ (hu.mem _ (hle (hab.trans (hbc.trans hc))))).1 (t₁.comp t₂) hw
  · intro c _ hc w hw
    refine (step_cts h1 h ha hP hu h6 h7 h8 (hle hc) hw).comp
      (continuous_const.add continuous_id).continuousOn fun a ha' => ?_
    show s + a ≤ s + c
    linarith [ha'.2]
  · intro v hv0 hv ε hε
    have hε' : 0 < min ε (1 / 100) := lt_min hε (by norm_num)
    obtain ⟨δ, hδ, H⟩ := good_left h1 h ha hP hu h6 h8 (hle hv) hε' (min_le_right _ _)
    refine ⟨δ, hδ, fun a _ hav hd w hw hPw => ?_⟩
    have g := H (s + a) (by linarith) (by rwa [add_sub_add_left_eq_sub])
    have h2 := g.2 w hw hPw
    rw [← hW _ (hle hv)] at h2
    exact h2.trans_le (min_le_left _ _)

end IGBlueprint.Lib.ArcRay
