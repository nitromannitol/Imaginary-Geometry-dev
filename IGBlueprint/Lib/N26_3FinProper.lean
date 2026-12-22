import IGBlueprint.Lib.N26_3FinRay
import IGBlueprint.Lib.N26_3FinMove
import IGBlueprint.Lib.N26_3FinCap
import IGBlueprint.Lib.N26_1FinMain

/-!
# Node 26.3: one ray of a proper background

`H22`, `H26` are the frozen statements of nodes 22.1 and 26.1. `ProperRay` collects what they say
about one ray of the family, centred at its seed. `near_proper` reads tiny exterior annuli about
the seed from the geometric traces; `divergent_proper` is the divergence of the capacities at a
thick boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

/-- the frozen statement of node 22.1 -/
def H22 : Prop := ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (_ : p.good) (_ : properData U m),
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧
          (IGBlueprint.PlaneGraph p → IGBlueprint.ExitGraph p m V O U)) ∧
    (∃ V, IGBlueprint.Exhausts U V) ∧
    (∀ V, IGBlueprint.Exhausts U V → ∃! J, IGBlueprint.Maximal p U m V J) ∧
    (IGBlueprint.PlaneGraph p → IGBlueprint.ProperGraph p U m)

/-- the frozen statement of node 26.1 -/
def H26 : Prop := ∀ (k : ℝ) (_ : flowing k) (U : Window) (m : ℂ → ℝ) (_ : properData U m),
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, IGBlueprint.Exhausts U V → ∀ J, IGBlueprint.Maximal p U m V J →
      let Z := fun y : IGBlueprint.MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i)))

section

variable {Ω : Type} [MeasurableSpace Ω] {b : Background} {k : ℝ} {P : Measure Ω} {z : ℕ → ℂ}
  {θ : ℕ → ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}

/-- What nodes 22.1 and 26.1 say about one centred ray. -/
structure ProperRay (b : Background) (k : ℝ) (P : Measure Ω) (z₀ : ℂ) (c : ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (W : Window) (V : ℕ → Window) (m : ℂ → ℝ) (J : Measure (MaxPair W)) : Prop where
  data : properData W m
  win : points W = (· + z₀) ⁻¹' points b.U
  exh : IGBlueprint.Exhausts W V
  exit : ∀ j, ExitPrescription (Seed.flow k 0 0) m (V j) (exitJoint (Seed.flow k 0 0) m (V j) W)
  max : IGBlueprint.Maximal (Seed.flow k 0 0) W m V J
  law : HasLawOn P (fun x => (γ x, moveField W z₀ c (h x))) J
  geo : ∀ x, Ray.geometry b.U z₀ (γ x) =
    fun j => (Zc V (γ x, moveField W z₀ c (h x)) j).map (translate z₀)

theorem exists_properRay (h22 : H22) (hs : SameField b k P z θ h γ) (hU : b.U ≠ ⊤) (i : ℕ) :
    ∃ c W V m J, ProperRay b k P (z i) c h (fun x => γ x i) W V m J := by
  obtain ⟨hk, ⟨hval, hconn, -⟩, hP, -, hray⟩ := hs
  obtain ⟨hz, -, hr⟩ := hray i
  rw [ite_eq_right hU] at hr
  obtain ⟨hG, -, hm, -⟩ : Greenian b.U ∧ b.U ≠ ⊤ ∧ Harmonic (points b.U) b.m ∧ _ :=
    hval.resolve_right fun h => hU h.1
  have hp := flow_good k hk
  have hd := N30_2Around.properData_around (θ i * (Seed.flow k 0 0).σ) hG hU hconn hm hz
  obtain ⟨h1, -, h3, -⟩ := h22 _ _ _ hp hd
  have he : IGBlueprint.Exhausts (around b.U (z i)) (exhauster (around b.U (z i))) :=
    Classical.epsilon_spec (exists_exhausts_of_proper hd)
  exact ⟨_, _, _, _, _, hd, N30_2Around.points_around hU _, he,
    fun j => exitJoint_spec (h1 _ (he.1 j).1).1.exists, Classical.epsilon_spec (h3 _ he).exists, hr,
    fun _ => rfl⟩

variable {z₀ : ℂ} {c : ℝ} {γ₀ : Ω → Ray} {W : Window} {V : ℕ → Window}
  {m : ℂ → ℝ} {J : Measure (MaxPair W)}

theorem ProperRay.adm (H : ProperRay b k P z₀ c h γ₀ W V m J) :
    ∀ᵐ y ∂J, ∀ j, Adm (Seed.flow k 0 0) (V j) (y.1 j) := by
  refine ae_all_iff.2 fun j => ?_
  have h1 := ae_adm (H.exit j)
  have hl := H.max.2.2 j
  rw [← hl.2] at h1
  exact ae_of_ae_map hl.1 h1

theorem ProperRay.aem (H : ProperRay b k P z₀ c h γ₀ W V m J) :
    AEMeasurable (Zc (U := W) V) J := by
  refine aemeasurable_pi_iff.2 fun j => ?_
  refine ((measurable_exitCurve (V j)).comp
    ((measurable_pi_apply j).comp measurable_fst)).aemeasurable.congr ?_
  filter_upwards [H.adm] with y hy
  exact exitCurve_eq _ (starts_of_adm (hy j))

theorem ProperRay.aem_geometry (H : ProperRay b k P z₀ c h γ₀ W V m J) :
    AEMeasurable (fun x => Ray.geometry b.U z₀ (γ₀ x)) P := by
  have h1 : Measurable fun Z : OpenPath => fun j => (Z j).map (translate z₀) :=
    measurable_pi_iff.2 fun j =>
      (measurable_mapCurve (N30_2Trace.continuous_translate z₀)).comp (measurable_pi_apply j)
  have h2 := H.aem
  rw [← H.law.2] at h2
  simp only [H.geo]
  exact h1.comp_aemeasurable (h2.comp_aemeasurable H.law.1)

/-- **Tiny annuli about the seed are read from the geometry.** -/
theorem ProperRay.near (h26 : H26) (hk : flowing k) (H : ProperRay b k P z₀ c h γ₀ W V m J)
    (hdiv : ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z₀ (γ₀ x)))
    (q : LQGMetric.TestC) {a' b' : ℝ} (ha : 0 < a') (hq : tsupport (q : ℂ → ℝ) ⊆ {w | ‖w‖ ∈ Ioo a' b'})
    (hb : closedBall z₀ b' ⊆ points b.U) (t : Test b.U) (ht : ∀ w, t (w + z₀) = q w) :
    ∃ Y : Ω → ℝ, Rd P (fun x => Ray.geometry b.U z₀ (γ₀ x)) Y ∧
      ∫⁻ x, ENNReal.ofReal ((h x t - Y x) ^ 2) ∂P ≤ ENNReal.ofReal ((2 * π) ^ 3 * wsq q 0) := by
  have hJ1 := H.max.1
  -- the index is read from the traces
  have hN : Rd J (Zc V) (Nc (U := W) V) := by
    have h1 := (h26 k hk W m H.data).2 V H.exh J H.max
    have h2 : J.restrict {y : MaxPair W | divergent W (Zc V y)} = J := by
      refine restrict_full H.law (hdiv.mono fun x hx => ?_)
      show Tendsto (fun n => capacity W (Zc V _ n).finiteTrace) atTop atTop
      refine Tendsto.congr (fun n => ?_) hx
      rw [H.geo, trace_translate, capacity_translate H.win]
    obtain ⟨-, f, hf, h3⟩ := h1
    replace h3 : ∀ᵐ y ∂J.restrict {y : MaxPair W | divergent W (Zc V y)},
        f (Zc V y) = Nc V y := h3
    rw [h2] at h3
    exact ⟨f, hf, h3⟩
  -- the posterior at every exit
  have hB : ∀ j, ∃ g, BankPosterior (exitJoint (Seed.flow k 0 0) m (V j) W)
      (fun e => e.exitTime (V j)) (period k) m g := fun j => by
    have hO := (H.exh.1 (j + 1)).1
    obtain ⟨g, hg⟩ := exists_plateau (U := W) hO.2.2.1 hO.2.2.2
    exact ⟨g, (h26 k hk W m H.data).1 (V j) (V (j + 1)) (H.exh.1 j).1 hO (H.exh.1 j).2 _
      (geometricExit_exit (H.exh.1 j).1 (H.exit j)) g hg⟩
  choose g hg using hB
  have hbW : closedBall 0 b' ⊆ points W := fun w hw => by
    rw [H.win]
    refine hb ?_
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    simpa using hw
  have hqb : tsupport (q : ℂ → ℝ) ⊆ points W := fun w hw =>
    hbW (mem_closedBall_zero_iff.2 (show ‖w‖ ∈ Ioo a' b' from hq hw).2.le)
  obtain ⟨Y, hY, hY2⟩ := proper_ray H.data H.exh H.exit hg H.max hN q hqb ha hq hbW
  set F : Ω → MaxPair W := fun x => (γ₀ x, moveField W z₀ c (h x)) with hF
  refine ⟨fun x => Y (F x) - c * mass (cut W q hqb), ?_, ?_⟩
  · refine Rd.comp (f := fun s : ℝ => s - c * mass (cut W q hqb)) ?_ (measurable_id.sub_const _)
    refine Rd.of_read (F := fun Z : OpenPath => fun j => (Z j).map (translate (-z₀)))
      (measurable_pi_iff.2 fun j => (measurable_mapCurve
        (N30_2Trace.continuous_translate _)).comp (measurable_pi_apply j))
      (ae_of_all _ fun x => ?_) (Rd.of_law H.law hY)
    funext j
    rw [H.geo]
    exact translate_cancel z₀ _
  · refine le_trans (le_of_eq ?_) hY2
    rw [← lintegral_law H.law]
    · refine lintegral_congr fun x => ?_
      show _ = ENNReal.ofReal ((moveField W z₀ c (h x) (cut W q hqb) - Y (F x)) ^ 2)
      rw [move_apply H.win c (h x) (cut W q hqb) t ht]
      congr 2; ring
    · refine ((AEMeasurable.sub ?_ (hY.aemeasurable H.aem)).pow_const 2).ennreal_ofReal
      exact ((LQGMetric.measurable_distOn_apply _).comp measurable_snd).aemeasurable

/-- **Thick boundaries: all traces have divergent capacity.** -/
theorem ProperRay.divergent (H : ProperRay b k P z₀ c h γ₀ W V m J) (hz : z₀ ∈ points b.U)
    (ht : thickBoundary b.U) : ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z₀ (γ₀ x)) := by
  have h1 := H.adm
  rw [← H.law.2] at h1
  filter_upwards [ae_of_ae_map H.law.1 h1] with x hx
  have hK : ∀ j, (Ray.geometry b.U z₀ (γ₀ x) j).finiteTrace =
      (· + z₀) '' (γ₀ x j).trace ((γ₀ x j).exitTime (V j)) := fun j => by
    rw [H.geo, trace_translate]
    congr 1
    exact finiteTrace_prefix ((hx j).geometricTo_le le_rfl)
  have hs : ∀ j, γ₀ x j ∈ Starts := fun j => starts_of_adm (hx j)
  have hopen : ∀ j, IsOpen ((· + z₀) '' points (V j)) := fun j =>
    (Homeomorph.addRight z₀).isOpenMap _ (V j).isOpen
  refine divergent_of_thick ht hz (W := fun j => (· + z₀) '' points (V j)) hopen
    (fun i j hij => image_mono (exhausts_mono H.exh hij)) ?_ (fun j => ?_) (fun j => ?_)
    (fun j => ?_) (fun j => ?_) fun j => ?_
  · rw [← image_iUnion, H.exh.2, H.win]
    exact fun w hw => ⟨w - z₀, by show w - z₀ + z₀ ∈ points b.U; rwa [sub_add_cancel],
      sub_add_cancel _ _⟩
  · rw [hK]; exact (compact_trace (hs j) _).image (continuous_id.add continuous_const)
  · rw [hK]
    exact (trace_isConnected (hx j).tendsto (hx j).continuous_η.continuousOn).isPreconnected.image
      _ (continuous_id.add continuous_const).continuousOn
  · rw [hK]; exact ⟨0, mem_insert _ _, zero_add _⟩
  · rw [hK]
    rintro _ ⟨w, hw, rfl⟩
    have h2 := (H.exh.1 j).1.2.2.2 ((hx j).trace_subset (H.exh.1 j).1.1 le_rfl hw)
    rw [H.win] at h2
    exact h2
  · rw [hK]
    refine ⟨_, ⟨_, mem_insert_of_mem _ ⟨_, mem_Iic.2 le_rfl, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨w, hw, he⟩
    exact (hx j).leaves.1 (add_right_cancel he ▸ hw)

end

end IGBlueprint.Lib.N26_3Fin
