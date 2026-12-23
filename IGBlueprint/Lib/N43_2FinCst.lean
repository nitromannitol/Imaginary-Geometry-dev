import IGBlueprint.Lib.N43_2FinEx
import IGBlueprint.Lib.N43_2FinChd
import IGBlueprint.Lib.N27_1Q3

/-!
# Node 43.2: null sets for a constant height

`flat_null`: in the field of a constant height almost every ray from a horizontal line misses a given null set. The field is
invariant under translations, so the landing points of these rays have translated laws; then Fubini.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N43_1Fin (gr conn_around inside_around)
open IGBlueprint.Lib.N25_1Fin (mem_around)
open IGBlueprint.Lib.N27_1Q3 (flat flat_valid flat_mean)

variable {k θ c : ℝ} {z : ℂ}

theorem flat_mean' (hk : 0 < k) (c : ℝ) : EqOn (flat c).mean (fun _ => c) H := fun _ hz =>
  (N42_1Fin.mean_word hk (flat_valid c) hz).symm.trans (flat_mean hk c hz)

/-- The translation of a field. -/
def tau (t : ℝ) : HField → HField := pullAdd hWin (fun z => z + (t : ℂ)) (fun _ => 0)

theorem measurable_tau (t : ℝ) : Measurable (tau t) := (N42_1Fin.conf_shift t).meas_pull continuousOn_const

theorem map_tau (hk : 0 < k) (c t : ℝ) : (flat c).law.map (tau t) = (flat c).law := by
  refine (N40_1Fin.map_start hk (flat_valid c) t).trans (N15_6.gffLaw_congr fun z hz => ?_)
  rw [N40_1Fin.mean_at hk (flat_valid c) t hz, flat_mean' hk c hz]
  exact flat_mean' hk c ((N42_1Fin.conf_shift t).maps hz)

theorem pull_shift {U V W : Window} {a d : ℂ} {c₁ c₂ : ℝ} (hV : ∀ u ∈ points V, u + a ∈ points U)
    (hW : ∀ u ∈ points W, u + d ∈ points V) (g : Fld U) :
    pullAdd W (fun u => u + d) (fun _ => c₂) (pullAdd V (fun u => u + a) (fun _ => c₁) g) =
      pullAdd W (fun u => u + (d + a)) (fun _ => c₁ + c₂) g := by
  have h := N4_6FieldCompose.pullAdd_comp (U := U) (V := V) (W := W) (f := fun u => u + a) (g := fun u => u + d)
    (a := fun _ => c₁) (b := fun _ => c₂) (differentiableOn_id.add_const a) (fun _ _ _ _ h => add_right_cancel h) hV
    continuousOn_const (differentiableOn_id.add_const d) (fun _ _ _ _ h => add_right_cancel h) hW continuousOn_const g
  rw [h]
  congr 1
  funext u
  show u + d + a = _
  rw [add_assoc]

theorem restrict_shift {U V : Window} (hV : V ≤ U) (g : Fld U) :
    restrictField V g = pullAdd V (fun u => u + 0) (fun _ => 0) g := by
  rw [← N27_3Fin.pullAdd_self hV]
  simp only [add_zero]

theorem win_ext {V W : Window} (h : ∀ u, u ∈ points V ↔ u ∈ points W) : V = W := TopologicalSpace.Opens.ext (Set.ext h)

/-- The exit positions of the translated ray. -/
theorem ev_shift {W O : Window} (hO : points O ⊆ H) (w : ℂ) (t : ℝ) (h : HField) :
    ev k θ (w + t) (around W (-t)) (around O (-t)) (restrictField (around O (-t)) h) =
      ev k θ w W O (restrictField O (tau t h)) + t := by
  have hO' : points (around O (-(t : ℂ))) ⊆ H := fun u hu => by
    have h1 : 0 < (u + -(t : ℂ)).im := hO (mem_around.1 hu)
    show 0 < u.im
    simpa using h1
  have e1 : ∀ X : Window, around (around X (-(t : ℂ))) (w + t) = around X w := fun X => win_ext fun u => by
    rw [mem_around, mem_around, mem_around, show u + (w + t) + -(t : ℂ) = u + w by ring]
  have m1 : ∀ u ∈ points (around O w), u + (w + t) ∈ points (around O (-(t : ℂ))) := fun u hu => by
    rw [mem_around, show u + (w + t) + -(t : ℂ) = u + w by ring]; exact mem_around.1 hu
  have h2 : ∀ (B B' : Window) (hB : B' = B) (V V' : Window) (hV : V' = V) (G : (X : Window) → Fld X),
      gr (sd k) V' B' (reduceField (sd k).r (G B')) = gr (sd k) V B (reduceField (sd k).r (G B)) := by
    rintro B _ rfl V _ rfl G; rfl
  have h3 : moveField (around O w) (w + t) (θ * (sd k).σ) (restrictField (around O (-(t : ℂ))) h) =
      moveField (around O w) w (θ * (sd k).σ) (restrictField O (tau t h)) := by
    unfold moveField tau
    rw [restrict_shift hO', restrict_shift hO, pull_shift (fun u hu => by rw [add_zero]; exact hO' hu) m1,
      pull_shift (V := hWin) (fun u hu => (N42_1Fin.conf_shift t).maps hu) (fun u hu => by rw [add_zero]; exact hO hu),
      pull_shift (fun u hu => by rw [zero_add]; exact (N42_1Fin.conf_shift t).maps (hO hu)) (fun u hu => mem_around.1 hu)]
    simp only [zero_add, add_zero]
  unfold ev rd
  rw [h2 _ _ (e1 O) _ _ (e1 W) (fun X => moveField X (w + t) (θ * (sd k).σ) (restrictField (around O (-(t : ℂ))) h)), h3]
  ring

/-- The levels from a level which contains the seed, translated. -/
theorem levels_lev {w : ℂ} {m : ℕ} (hw : w ∈ points (lev m)) (t : ℝ) :
    Levels (fun n => around (lev (n + m)) (-(t : ℂ))) (w + t) where
  mem n := by
    rw [mem_around, add_neg_cancel_right]; exact lev_mono (Nat.le_add_left m n) hw
  conn n := conn_around (lev_conn _)
  step n := by
    have := inside_around (z := -(t : ℂ)) (lev_step (n + m))
    rwa [show n + m + 1 = n + 1 + m by ring] at this
  inH n := by
    have h1 := inside_around (z := -(t : ℂ)) (lev_in (n + m))
    refine ⟨h1.1, fun u hu => ?_⟩
    have h2 : 0 < (u + -(t : ℂ)).im := mem_around.1 (h1.2 hu)
    show 0 < u.im
    simpa using h2

theorem tendsto_re {e : ℕ → ℂ} {x : ℝ} (h : Tendsto (fun n => pt (e n)) atTop (𝓝 (realPt x))) :
    Tendsto (fun n => (e n).re) atTop (𝓝 x) := by
  have h1 : Tendsto e atTop (𝓝 (x : ℂ)) :=
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).toIsEmbedding.tendsto_nhds_iff.2 h
  have h2 := (Complex.continuous_re.tendsto (x : ℂ)).comp h1
  rw [Complex.ofReal_re] at h2
  exact h2

/-- **Null sets for a constant height.** -/
theorem flat_null (hk : flowing k) (θ c : ℝ) {w : ℂ} (hw : w ∈ H) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : volume A = 0) :
    ∀ᵐ t : ℝ, ∀ᵐ h ∂(flat c).law, ∀ x ∈ A, ¬ Lands k θ (flat c) (w + t) h (realPt x) := by
  have hF : ∃ F, PlaneVersion (sd k) F := N43_1Fin.version_of frozen28_3 hk
  have hP := isProb_law hk (flat_valid c)
  obtain ⟨m, hm⟩ := exists_lev isCompact_singleton (singleton_subset_iff.2 hw)
  have hm : w ∈ points (lev m) := hm rfl
  let E : ℕ → HField → ℂ := fun n h => ev k θ w (lev (n + m)) (lev (n + 1 + m)) (restrictField (lev (n + 1 + m)) h)
  have hsub : ∀ n, lev n ≤ hWin := lev_sub
  have hE : ∀ n, Measurable (E n) := fun n => by
    refine (measurable_ev hk hF (lev_mono (Nat.le_add_left m n) hm) ?_).comp (N25_2.measurable_restrictField (hsub _))
    have := lev_step (n + m)
    rwa [show n + m + 1 = n + 1 + m by ring] at this
  let L : HField → ℝ := fun h => limsup (fun n => (E n h).re) atTop
  have hL : Measurable L := Measurable.limsup fun n => Complex.measurable_re.comp (hE n)
  have h1 : ∀ᵐ t : ℝ, ∀ᵐ h ∂(flat c).law, L h + t ∉ A := by
    refine (Measure.ae_ae_comm (p := fun (t : ℝ) (h : HField) => L h + t ∉ A) ?_).2 (ae_of_all _ fun h => ?_)
    · exact ((hL.comp measurable_snd).add measurable_fst) hA.compl
    · exact (measurePreserving_add_left volume (L h)).quasiMeasurePreserving.ae
        (p := fun x => x ∉ A) (measure_eq_zero_iff_ae_notMem.1 hA0)
  filter_upwards [h1] with t ht
  have hwt : w + t ∈ H := (N42_1Fin.conf_shift t).maps hw
  rw [← map_tau hk.1 c t] at ht
  have h2 := ae_of_ae_map (measurable_tau t).aemeasurable ht
  rw [map_tau hk.1 c t] at ht
  filter_upwards [h2, exit_codes (θ := θ) hk hF (flat_valid c) (levels_lev hm t), ae_fine_half (θ := θ) hk (flat_valid c) hwt]
    with h h3 ⟨T, h4⟩ h5 x hx hl
  refine h3 ?_
  have hPa := path_of_fine h5
  have h6 := exits_late (levels_lev hm t) hPa h4 fun s hs _ => by
    obtain ⟨n, hn⟩ := exists_lev isCompact_singleton (singleton_subset_iff.2
      (show Xr k θ (flat c) (w + t) h s + -(t : ℂ) ∈ H by
        have : 0 < (Xr k θ (flat c) (w + t) h s).im := hPa.maps hs
        show 0 < (Xr k θ (flat c) (w + t) h s + -(t : ℂ)).im
        simpa using this))
    exact mem_iUnion.2 ⟨n, mem_around.2 (lev_mono (Nat.le_add_right n m) (hn rfl))⟩
  have h7 := (lands_iff.1 hl).comp h6
  have h8 : ∀ n, Xr k θ (flat c) (w + t) h (T n) = E n (tau t h) + t := fun n => by
    rw [← h4.eq n]
    exact ev_shift (lev_sub _) w t h
  have h9 := tendsto_re (e := fun n => E n (tau t h) + t) (x := x) (h7.congr fun n => congrArg pt (h8 n))
  have h10 : Tendsto (fun n => (E n (tau t h)).re) atTop (𝓝 (x - t)) := by
    refine (h9.sub_const t).congr fun n => ?_
    simp
  show L (tau t h) + t ∈ A
  rw [show L (tau t h) = x - t from h10.limsup_eq, sub_add_cancel]
  exact hx

end IGBlueprint.Lib.N43_2Fin
