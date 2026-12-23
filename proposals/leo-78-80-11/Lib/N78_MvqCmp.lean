import IGBlueprint.Lib.N43_5FinArG
import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N79_1PrefixLine

/-!
# Node 78.1, `CornerStep`: the complement of a line

`disc_chart`: a component of the complement of a line has a chart, continuous on the closed disc, in which a point passed once has at most two preimages.
`half_chart`: the same on the half-plane, with none of them at the pole. `same_comp`: the last piece of a simple line does not separate its two sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rmob rmob_pt rmob_pole rmob_half)
open IGBlueprint.Lib.N34_5FinDsk (mob hasDeriv_mob)

local notation "I" => unitInterval

/-- The line `c` with everything outside the half-plane. -/
def wl (c : Curve) : Region := halfᶜ ∪ c.trace

theorem wl_closed (c : Curve) : IsClosed (wl c) := N15_3Acc.isClosed_compl_half.union (N43_5Fin.isClosed_trace' c)

theorem wl_compl (c : Curve) : (wl c)ᶜ = pt '' (H \ c.finiteTrace) := by
  unfold wl
  rw [compl_union, compl_compl]
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩; exact ⟨z, ⟨hz, h⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨mem_image_of_mem _ hz.1, hz.2⟩

theorem run_conn (c : Curve) {J : Set ℝ} (hJ : IsPreconnected J) : IsPreconnected (c.run '' J) :=
  hJ.image _ (N17_2Window.continuous_run c).continuousOn

/-- A set covered by two connected parts has at most two components. -/
theorem comps_two {S A B : Set Sph} (hA : IsPreconnected A) (hB : IsPreconnected B) (hAS : A ⊆ S) (hBS : B ⊆ S) (h : S ⊆ A ∪ B) :
    ∃ U V, componentsOf S ⊆ {U, V} := by
  have key : ∀ {A : Set Sph}, IsPreconnected A → A ⊆ S → ∃ U, ∀ z ∈ A, connectedComponentIn S z = U := by
    intro A hA hAS
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, fun z hz => hz.elim⟩
    · exact ⟨connectedComponentIn S a, fun z hz => (connectedComponentIn_eq (hA.subset_connectedComponentIn ha hAS hz)).symm⟩
  obtain ⟨U, hU⟩ := key hA hAS
  obtain ⟨V, hV⟩ := key hB hBS
  refine ⟨U, V, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases h hz with h | h
  · exact .inl (hU z h)
  · exact .inr (hV z h)

variable {c : Curve} {p : Sph} {t : ℝ} {V : Set ℂ}

theorem comps_le (hout : c.run 0 ∉ half ∨ c.run 1 ∉ half) (ht : t ∈ I) (hp : c.run t = p) (hph : p ∈ half) (honce : ∀ v ∈ I, c.run v = p → v = t) :
    ∃ U V, componentsOf (wl c \ {p}) ⊆ {U, V} := by
  have hsub : ∀ {J : Set ℝ}, J ⊆ I → t ∉ J → c.run '' J ⊆ wl c \ {p} := by
    rintro J hJ hn _ ⟨v, hv, rfl⟩
    exact ⟨.inr ⟨v, hJ hv, rfl⟩, fun e => hn (honce v (hJ hv) e ▸ hv)⟩
  have h0 : halfᶜ ⊆ wl c \ {p} := fun x hx => ⟨.inl hx, fun e => hx (e ▸ hph)⟩
  have hc0 := N15_3Acc.isConnected_compl_half.isPreconnected
  have s1 : Ico 0 t ⊆ I := fun v hv => ⟨hv.1, hv.2.le.trans ht.2⟩
  have s2 : Ioc t 1 ⊆ I := fun v hv => ⟨ht.1.trans hv.1.le, hv.2⟩
  have cov : wl c \ {p} ⊆ halfᶜ ∪ (c.run '' Ico 0 t ∪ c.run '' Ioc t 1) := by
    rintro x ⟨hx | ⟨v, hv, rfl⟩, hxp⟩
    · exact .inl hx
    · rcases lt_trichotomy v t with h | h | h
      · exact .inr (.inl ⟨v, ⟨hv.1, h⟩, rfl⟩)
      · exact absurd (h ▸ hp) hxp
      · exact .inr (.inr ⟨v, ⟨h, hv.2⟩, rfl⟩)
  have g1 := run_conn c (isPreconnected_Ico (a := (0 : ℝ)) (b := t))
  have g2 := run_conn c (isPreconnected_Ioc (a := t) (b := (1 : ℝ)))
  have n1 := hsub s1 (fun h => lt_irrefl _ h.2)
  have n2 := hsub s2 (fun h => lt_irrefl _ h.1)
  rcases hout with h | h
  · have ht0 : 0 < t := ht.1.lt_of_ne fun e => h (by rw [e, hp]; exact hph)
    refine comps_two (hc0.union _ h (mem_image_of_mem c.run (show (0 : ℝ) ∈ Ico 0 t from ⟨le_rfl, ht0⟩)) g1) g2 (union_subset h0 n1) n2 (cov.trans ?_)
    rw [union_assoc]
  · have ht0 : t < 1 := ht.2.lt_of_ne fun e => h (by rw [← e, hp]; exact hph)
    refine comps_two (hc0.union _ h (mem_image_of_mem c.run (show (1 : ℝ) ∈ Ioc t 1 from ⟨ht0, le_rfl⟩)) g2) g1 (union_subset h0 n2) n1 (cov.trans ?_)
    rw [union_assoc, union_comm (c.run '' Ioc t 1)]

/-- **The chart on the disc.** -/
theorem disc_chart (hout : c.run 0 ∉ half ∨ c.run 1 ∉ half) (ht : t ∈ I) (hp : c.run t = p) (hph : p ∈ half) (honce : ∀ v ∈ I, c.run v = p → v = t)
    (hV : IsComp (H \ c.finiteTrace) V) : ∃ g : SphereMap, Extended g disc (pt '' V) ∧ (accesses g p).encard ≤ 2 := by
  have hU : IsComp (wl c)ᶜ (pt '' V) := by rw [wl_compl]; exact N43_5Fin.isComp_pt hV
  have hconn : IsConnected (wl c) := by
    have h1 : IsConnected c.trace := ⟨⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, run_conn c isPreconnected_Icc⟩
    refine N15_3Acc.isConnected_compl_half.union ?_ h1
    rcases hout with h | h
    · exact ⟨_, h, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact ⟨_, h, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hnt : (wl c).Nontrivial :=
    ⟨pt 0, .inl (N15_3Acc.mem_compl_half.2 (by simp)), pole, .inl N15_3Acc.pole_mem_compl_half, OnePoint.coe_ne_infty _⟩
  have hloc : SphereRiemann.LocConn (wl c) :=
    HydroTrack.locConn_union N15_3Acc.isClosed_compl_half (N43_5Fin.isClosed_trace' c) N15_3Acc.locConn_compl_half (N77_3Fin.locConn_trace c)
  obtain ⟨g, hg⟩ := SphereRiemann.exists_extended (wl_closed c).isCompact hconn hnt (SphereRiemann.locallyConnectedSpace_of_locConn hloc) hU
  obtain ⟨U, W, hUW⟩ := comps_le hout ht hp hph honce
  refine ⟨g, hg, (SectorSeparation.accesses_le (wl_closed c) hU hg p ((toFinite _).subset hUW)).trans ((encard_le_encard hUW).trans ?_)⟩
  refine (encard_insert_le _ _).trans ?_
  rw [encard_singleton]; norm_num

theorem mem_circle {w : Sph} (h1 : w ∈ closure disc) (h2 : w ∉ disc) : w ∈ unitCircle := by
  have h0 : closure disc ⊆ pt '' closedBall (0 : ℂ) 1 :=
    closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  obtain ⟨z, hz, rfl⟩ := h0 h1
  refine ⟨z, ?_, rfl⟩
  have h3 : ¬ ‖z‖ < 1 := fun h => h2 ⟨z, mem_ball_zero_iff.2 h, rfl⟩
  exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 h3))

theorem mem_acc {g : SphereMap} {U : Region} (hg : Extended g disc U) (hpU : p ∉ U) {w : Sph} (hw : w ∈ closure disc) (h : g w = p) : w ∈ accesses g p :=
  ⟨mem_circle hw fun h' => hpU (h ▸ hg.1.2.2.1.mapsTo h'), h⟩

/-- **The chart on the half-plane**, without a preimage of `p` at the pole. -/
theorem half_chart (hout : c.run 0 ∉ half ∨ c.run 1 ∉ half) (ht : t ∈ I) (hp : c.run t = p) (hph : p ∈ half) (honce : ∀ v ∈ I, c.run v = p → v = t)
    (hV : IsComp (H \ c.finiteTrace) V) :
    ∃ f : SphereMap, Extended f half (pt '' V) ∧ f pole ≠ p ∧ {w | w ∈ closure half ∧ f w = p}.Finite := by
  obtain ⟨g, hg, hle⟩ := disc_chart hout ht hp hph honce hV
  have hpV : p ∉ pt '' V := by
    obtain ⟨z, hz, rfl⟩ := hV
    rintro ⟨w, hw, e⟩
    exact (connectedComponentIn_subset _ _ hw).2 (show pt w ∈ c.trace from e ▸ ⟨t, ht, hp⟩)
  have hfin : (accesses g p).Finite := finite_of_encard_le_coe (k := 2) hle
  obtain ⟨l, hl, hln⟩ : ∃ l : ℂ, ‖l‖ = 1 ∧ pt l ∉ accesses g p := by
    by_contra hcon
    push Not at hcon
    have hinf : (sphere (0 : ℂ) 1).Infinite := by
      have : (sphere (0 : ℂ) 1).Infinite := by
        have h1 : (Ioc (-Real.pi) Real.pi).Infinite := Ioc_infinite (by linarith [Real.pi_pos])
        refine (h1.image (f := fun x : ℝ => Complex.exp (x * Complex.I)) fun x hx y hy e => ?_).mono ?_
        · have := congrArg Complex.arg e
          simp only at this
          rwa [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨hx.1, by linarith [hx.2]⟩,
            (toIocMod_eq_self _).2 ⟨hy.1, by linarith [hy.2]⟩] at this
        · rintro _ ⟨x, -, rfl⟩
          exact mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I x)
      exact this
    refine (hinf.image (f := pt) OnePoint.coe_injective.injOn) (hfin.subset ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact hcon z (mem_sphere_zero_iff_norm.1 hz)
  have hl0 : l ≠ 0 := by
    rintro rfl
    simp at hl
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  set T := rmob Complex.I l hI hl0 with hT
  have hTi : T '' closure half = closure disc := by rw [← rmob_half hI hl hl0, T.image_closure]
  refine ⟨g ∘ T, HydroBdry.extended_comp hg (rmob_half hI hl hl0) HydroBdry.isRegion_half' ?_, fun h => ?_, ?_⟩
  · intro w hw
    have hw' : w ∈ H := N6_6.mem_of_pt_mem_half hw
    refine ⟨_, rmob_pt hI hl0 (le_of_lt hw'), ?_⟩
    refine ((hasDeriv_mob hI (le_of_lt hw')).differentiableAt.const_mul l).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw'] with v hv
    show value (rmob Complex.I l hI hl0 (pt v)) = _
    rw [rmob_pt hI hl0 (le_of_lt hv)]
    rfl
  · have h1 : T pole = pt l := rmob_pole hI hl0
    exact hln ⟨mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 hl), by rw [← h1]; exact h⟩
  · refine Finite.of_finite_image (f := T) (hfin.subset ?_) T.injective.injOn
    rintro _ ⟨w, ⟨hw, he⟩, rfl⟩
    exact mem_acc hg hpV (hTi ▸ mem_image_of_mem T hw) he

/-- **The last piece of a simple line does not separate its sides.** -/
theorem same_comp {σ u : ℝ} (hs : c.Simple) (h0 : c.run 0 ∉ half) (hσ : 0 ≤ σ) (hσ1 : σ < 1) (hin : ∀ v ∈ Icc σ 1, c.run v ∈ half) (hu : u ∈ Ioc σ 1)
    {P Q : Set ℂ} (hP : IsPreconnected P) (hQ : IsPreconnected Q) (hPs : P ⊆ H \ c.finiteTrace) (hQs : Q ⊆ H \ c.finiteTrace)
    (hPu : c.run u ∈ closure (pt '' P)) (hQu : c.run u ∈ closure (pt '' Q)) {a b : ℂ} (ha : a ∈ P) (hb : b ∈ Q) :
    b ∈ connectedComponentIn (H \ c.finiteTrace) a := by
  have hsI : Icc σ 1 ⊆ I := Icc_subset_Icc_left hσ
  have hcr := N17_2Window.continuous_run c
  set A : Set Sph := halfᶜ ∪ c.run '' Icc 0 σ with hA
  set B : Set Sph := c.run '' Icc σ 1 with hB
  have hAB : A ∪ B = wl c := by
    show halfᶜ ∪ c.run '' Icc 0 σ ∪ c.run '' Icc σ 1 = halfᶜ ∪ c.trace
    rw [union_assoc, ← image_union, Icc_union_Icc_eq_Icc hσ hσ1.le]; rfl
  have hI : A ∩ B = {c.run σ} := by
    ext x
    constructor
    · rintro ⟨hx | ⟨v, hv, rfl⟩, w, hw, e⟩
      · exact absurd (e ▸ hin w hw) hx
      · have : w = v := hs (hsI hw) ⟨hv.1, hv.2.trans hσ1.le⟩ e
        rw [show v = σ from le_antisymm hv.2 (this ▸ hw.1)]; rfl
    · rintro rfl
      exact ⟨.inr ⟨σ, ⟨hσ, le_rfl⟩, rfl⟩, σ, ⟨le_rfl, hσ1.le⟩, rfl⟩
  have hcA : IsClosed A := N15_3Acc.isClosed_compl_half.union ((isCompact_Icc.image hcr).isClosed)
  have hcB : IsClosed B := (isCompact_Icc.image hcr).isClosed
  have off : ∀ {R : Set ℂ}, R ⊆ H \ c.finiteTrace → Disjoint (pt '' R) (wl c) := fun hR => by
    rw [← subset_compl_iff_disjoint_right, wl_compl]; exact image_mono hR
  have huA : c.run u ∉ A := by
    rintro (h | ⟨v, hv, e⟩)
    · exact h (hin u (Ioc_subset_Icc_self hu))
    · have := hs ⟨hv.1, hv.2.trans hσ1.le⟩ (hsI (Ioc_subset_Icc_self hu)) e
      linarith [hv.2, hu.1]
  have ins : ∀ {R : Set ℂ}, IsPreconnected R → c.run u ∈ closure (pt '' R) → IsPreconnected (insert (c.run u) (pt '' R)) := fun hR hc =>
    (hR.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _) (insert_subset hc subset_closure)
  have insA : ∀ {R : Set ℂ}, R ⊆ H \ c.finiteTrace → Disjoint (insert (c.run u) (pt '' R)) A := fun hR =>
    disjoint_insert_left.2 ⟨huA, (off hR).mono_right (hAB ▸ subset_union_left)⟩
  have hBc : IsPreconnected Bᶜ := by
    have h1 := N74_1Full.isConnected_compl_trace (N79_1PrefixLine.simple_part hs ⟨hσ, hσ1.le⟩ ⟨zero_le_one, le_rfl⟩ hσ1)
    rw [N15_1.trace_part c hσ hσ1.le le_rfl] at h1
    exact h1.isPreconnected
  have inB : ∀ {R : Set ℂ} {x : ℂ}, R ⊆ H \ c.finiteTrace → x ∈ R → pt x ∈ Bᶜ := fun hR hx hB' =>
    disjoint_left.1 (off hR) (mem_image_of_mem pt hx) (hAB ▸ Or.inr hB')
  obtain ⟨E, hE, haE, hbE, hEd⟩ := N11_4Rba.jan_join hcA hcB (hI ▸ isPreconnected_singleton)
    ((ins hP hPu).union (c.run u) (mem_insert _ _) (mem_insert _ _) (ins hQ hQu)) hBc ((insA hPs).union_left (insA hQs)) disjoint_compl_left
    (a := pt a) (b := pt b) (.inl (.inr (mem_image_of_mem pt ha))) (.inr (.inr (mem_image_of_mem pt hb))) (inB hPs ha) (inB hQs hb)
  rw [hAB, ← subset_compl_iff_disjoint_right, wl_compl] at hEd
  have h2 : pt '' (pt ⁻¹' E) = E := image_preimage_eq_of_subset (hEd.trans (image_subset_range _ _))
  have h3 : IsPreconnected (pt ⁻¹' E) := by
    rw [← OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image]
    show IsPreconnected (pt '' (pt ⁻¹' E))
    rwa [h2]
  refine h3.subset_connectedComponentIn haE (fun x hx => ?_) hbE
  obtain ⟨y, hy, e⟩ := hEd hx
  exact OnePoint.coe_injective e ▸ hy

end IGBlueprint.Lib.N78_Mvq
