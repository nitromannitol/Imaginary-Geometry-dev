import IGBlueprint.Lib.N27_5FinLoc
import IGBlueprint.Lib.N27_5FinLRKer
import IGBlueprint.Lib.N27_5FinLRInd
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N26_1FinMain
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N5_2P

/-!
# Node 27.5: the reading of an ordinary exit path

`rdAt r z O h`: the field `h` on `O` seen from `z`, modulo the period. `kz hp z B O`: the conditional law,
given a field on `O`, of the exit path from `B` of the ray started at `z`. `ray_given`: every ray of an
ordinary family over a proper field has this conditional law, given the whole field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5FinLR

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_5Fin (pth Obs cst)
open N21_2Fin (GivenL)
open N25_1Fin (mem_around)

variable {p : Seed} {U B O : Window} {z : ℂ} {k : ℝ}

/-- The field on `O` seen from `z`, modulo the period. -/
def rdAt (r : ℝ) (z : ℂ) (O : Window) (h : Fld O) : ModField (around O z) r :=
  reduceField r (moveField (around O z) z 0 h)

theorem measurable_rdAt (r : ℝ) (z : ℂ) (O : Window) : Measurable (rdAt r z O) :=
  (measurable_reduceField r).comp (measurable_moveField around_maps)

theorem measurable_map_translate (z : ℂ) : Measurable fun c : Curve => c.map (translate z) :=
  N61_1.measurable_cmap (N5_2.continuous_translate z)

/-- The conditional law of the exit path from `B`, given a field on `O`. -/
def kz (hp : p.good) (z : ℂ) (B O : Window) : Kernel (Fld O) Curve :=
  ((ker hp (around B z) (around O z)).comap (rdAt p.r z O) (measurable_rdAt _ _ _)).map
    fun c => c.map (translate z)

instance (hp : p.good) (z : ℂ) (B O : Window) : IsMarkovKernel (kz hp z B O) :=
  Kernel.IsMarkovKernel.map _ (measurable_map_translate z)

theorem kz_apply (hp : p.good) (z : ℂ) (B O : Window) (h : Fld O) : kz hp z B O h =
    (ker hp (around B z) (around O z) (rdAt p.r z O h)).map fun c => c.map (translate z) :=
  Kernel.map_apply _ (measurable_map_translate z) _

theorem cst_apply (O : Window) (c : ℝ) (φ : Test O) : cst O c φ = c * mass φ :=
  N21_2Fin.regular_const c φ

/-- The moved field of `U`, restricted, is the moved restriction. -/
theorem move_restrict (hO : O ≤ U) (z : ℂ) (c : ℝ) (g : Fld U) :
    restrictField (around O z) (moveField (around U z) z c g) =
      moveField (around O z) z 0 (restrictField O g + cst O c) := by
  have hO' : around O z ≤ around U z := fun w hw => mem_around.2 (hO (mem_around.1 hw))
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2.restrictField_eq hO', InteractingSLE.GFF.restrictDist_apply,
    moveField_apply around_maps, moveField_apply around_maps, zero_mul, add_zero]
  show _ = restrictField O g (bk z around_maps φ) + cst O c (bk z around_maps φ)
  rw [cst_apply, mass_bk, N25_2.restrictField_eq hO, InteractingSLE.GFF.restrictDist_apply]
  have e1 : bk z around_maps (InteractingSLE.GFF.testIncl (around O z) (around U z) φ) =
      InteractingSLE.GFF.testIncl O U (bk z around_maps φ) := by
    ext w
    rw [bk_apply]
    exact (congrFun (InteractingSLE.GFF.coe_testIncl hO' φ) (w - z)).trans
      (congrFun (InteractingSLE.GFF.coe_testIncl hO (bk z around_maps φ)) w).symm
  have e2 : mass (InteractingSLE.GFF.testIncl (around O z) (around U z) φ) = mass φ := by
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun w => congrFun (InteractingSLE.GFF.coe_testIncl hO' φ) w)
  rw [e1, e2]

theorem rd_move (r : ℝ) (hO : O ≤ U) (z : ℂ) (c : ℝ) (g : Fld U) :
    rd r (around O z) (moveField (around U z) z c g) = rdAt r z O (restrictField O g + cst O c) :=
  congrArg (reduceField r) (move_restrict hO z c g)

theorem rdAt_period (r : ℝ) (z : ℂ) (O : Window) (h : Fld O) (n : ℤ) :
    rdAt r z O (h + cst O (n * r)) = rdAt r z O h := by
  refine (Quot.sound ⟨n, ?_⟩).symm
  refine N25_2.fld_ext fun φ => ?_
  rw [N21_2Fin.shift_apply, moveField_apply around_maps, moveField_apply around_maps]
  show h _ + cst O (n * r) _ + _ = _
  rw [cst_apply, mass_bk]
  ring

theorem kz_period (hp : p.good) (z : ℂ) (B O : Window) (h : Fld O) (n : ℤ) :
    kz hp z B O (h + cst O (n * p.r)) = kz hp z B O h := by
  rw [kz_apply, kz_apply, rdAt_period]

/-! ### Windows seen from a seed -/

theorem points_around_eq (U : Window) (z : ℂ) : points (around U z) = Homeomorph.addRight z ⁻¹' points U := by
  ext w; exact mem_around

theorem closure_around (U : Window) (z : ℂ) :
    closure (points (around U z)) = Homeomorph.addRight z ⁻¹' closure (points U) := by
  rw [points_around_eq, Homeomorph.preimage_closure]

theorem inside_around {V W : Window} (h : insideCompactly V W) (z : ℂ) :
    insideCompactly (around V z) (around W z) := by
  refine ⟨?_, ?_⟩
  · rw [closure_around]; exact (Homeomorph.addRight z).isCompact_preimage.2 h.1
  · rw [closure_around, points_around_eq]; exact preimage_mono h.2

theorem obs_exit (h : Obs z B O) (hU : O ≤ U) : exitWindow (around B z) (around U z) := by
  refine ⟨mem_around.2 (by rw [zero_add]; exact h.mem), ?_, inside_around ⟨h.inside.1, h.inside.2.trans hU⟩ z⟩
  rw [points_around_eq]
  exact (Homeomorph.addRight z).isConnected_preimage.2 h.conn

/-! ### The rays of an ordinary family -/

variable {Ω : Type} [MeasurableSpace Ω] {Λ : Measure Ω}

/-- What an ordinary family over a proper field with zero mean says of one ray. -/
theorem sample_law (hU : U ≠ ⊤) {ζ : ℕ → ℂ} {θ : ℕ → ℝ} {g : Ω → Fld U} {δ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily (.proper U 0) k Λ ζ θ g δ) (i : ℕ) :
    properData (around U (ζ i)) (fun w => (0 : ℂ → ℝ) (w + ζ i) + θ i * chi k) ∧
      HasLawOn Λ (fun x => (δ x i, moveField (around U (ζ i)) (ζ i) (θ i * chi k) (g x)))
        (maximal (Seed.flow k 0 0) (around U (ζ i)) fun w => (0 : ℂ → ℝ) (w + ζ i) + θ i * chi k) := by
  obtain ⟨hz, -, hs⟩ := hf.2.2.2.2.1 i
  have hs' := (ite_eq_right hU ▸ hs : HasLawOn Λ _ _)
  rcases hf.2.1.1 with ⟨h1, h2, h3, -⟩ | ⟨h1, -⟩
  · exact ⟨N30_2Around.properData_around _ h1 hU hf.2.1.2.1 h3 hz, hs'⟩
  · exact absurd h1 hU

/-- The path of a ray up to its exit is a measurable function of the ray, up to a null set. -/
theorem exists_pth (hk : flowing k) (hU : U ≠ ⊤) {ζ : ℕ → ℂ} {θ : ℕ → ℝ} {g : Ω → Fld U}
    {δ : Ω → ℕ → Ray} (hf : OrdinaryFamily (.proper U 0) k Λ ζ θ g δ) (i : ℕ) (hB : Obs (ζ i) B O)
    (hO : insideCompactly O U) : ∃ Φ : Ray → Curve, Measurable Φ ∧
      (∀ᵐ x ∂Λ, pth U (ζ i) B (δ x i) = Φ (δ x i)) ∧
      ∀ᵐ x ∂Λ, pth U (ζ i) B (δ x i) =
        (exitCurve (around B (ζ i)) (Ray.stop (around U (ζ i)) (around B (ζ i)) (δ x i))).map
          (translate (ζ i)) := by
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  obtain ⟨hd, hlaw⟩ := sample_law hU hf i
  have hV := obs_exit hB (U := U) (subset_closure.trans hO.2)
  have hrg := N25_1Fin.rg_proper (N25_1Fin.exitLaws_of n22_1_of hp hd) hlaw
  obtain ⟨F, hF, hFe⟩ := N25_1Fin.aemeasurable_stop hrg hV.1 hV.2.2
  have h1 : ∀ᵐ x ∂Λ, pth U (ζ i) B (δ x i) =
      (exitCurve (around B (ζ i)) (Ray.stop (around U (ζ i)) (around B (ζ i)) (δ x i))).map
        (translate (ζ i)) := by
    filter_upwards [ae_stop hp hd hlaw hV] with x hx
    rw [exitCurve_eq _ (starts_of hx.good hx.tendsto)]
    rfl
  refine ⟨fun γ => (exitCurve (around B (ζ i)) (F γ)).map (translate (ζ i)),
    (measurable_map_translate _).comp ((measurable_exitCurve _).comp hF), ?_, h1⟩
  filter_upwards [h1, hFe] with x h2 h3
  rw [h2, h3]

theorem measurable_arg (hO : O ≤ U) (c : ℝ) : Measurable fun h : Fld U => restrictField O h + cst O c :=
  (N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField hO)

/-- **The conditional law of the exit path of a ray**, given the whole proper field. -/
theorem ray_given (hk : flowing k) (hU : U ≠ ⊤) {ζ : ℕ → ℂ} {θ : ℕ → ℝ} {g : Ω → Fld U}
    {δ : Ω → ℕ → Ray} (hf : OrdinaryFamily (.proper U 0) k Λ ζ θ g δ) (i : ℕ) (hB : Obs (ζ i) B O)
    (hO : insideCompactly O U) :
    GivenL Λ g (fun x => pth U (ζ i) B (δ x i))
      ((kz (N26_1Fin.flow_good k hk) (ζ i) B O).comap (fun h => restrictField O h + cst O (θ i * chi k))
        (measurable_arg (subset_closure.trans hO.2) _)) := by
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hOU : O ≤ U := subset_closure.trans hO.2
  obtain ⟨hd, hlaw⟩ := sample_law hU hf i
  have hV := obs_exit hB hOU
  have h1 := stop_given hp hd hlaw hV (inside_around hO (ζ i)) (inside_around hB.inside (ζ i))
  have hm : Measurable (moveField (around U (ζ i)) (ζ i) (θ i * chi k) : Fld U → _) :=
    measurable_moveField around_maps
  have hle : around O (ζ i) ≤ around U (ζ i) := subset_closure.trans (inside_around hO (ζ i)).2
  have h2 := h1.coarsen (g := moveField U (-ζ i) (-(θ i * chi k)))
    (measurable_moveField maps_around)
    (K' := (ker hp (around B (ζ i)) (around O (ζ i))).comap
      (fun h => rd _ (around O (ζ i)) (moveField (around U (ζ i)) (ζ i) (θ i * chi k) h))
      ((measurable_rd hle).comp hm))
    (ae_of_all _ fun x => by rw [Kernel.comap_apply, Kernel.comap_apply, move_forth])
  have h3 := h2.output (T := fun y => y.2.map (translate (ζ i)))
    ((measurable_map_translate _).comp measurable_snd)
    (K' := (kz hp (ζ i) B O).comap (fun h => restrictField O h + cst O (θ i * chi k))
      (measurable_arg hOU _)) (ae_of_all _ fun x => by
        rw [Kernel.comap_apply, Kernel.comap_apply, kz_apply, rd_move _ hOU])
  obtain ⟨-, -, -, h4⟩ := exists_pth hk hU hf i hB hO
  exact h3.congr (ae_of_all _ fun x => move_back_self (g x)) (h4.mono fun x hx => hx.symm)

end IGBlueprint.Lib.N27_5FinLR
