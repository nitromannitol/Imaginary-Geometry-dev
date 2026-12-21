import IGBlueprint.S27Order
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N37_3Mush
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4CorridorCaps

/-!
# Node 27.4, part 38: exact monotone time-reparameterization invariance under `Curve.through`
truncation and a.s. countable corridor covering (`hcover_one`, `hcover_two`)

For any simple interior gate curve `c` (starting at `realPt x`, finite on `Ico 0 1`, staying in
`half` on `Ioo 0 1`) and any `T ∈ Ioc 0 1` (specifically `T = (c.map (translate (-x))).firstTime
N.inner.edge.trace` for a mushroom nest `N`):
* `MonoSubPassage a' a φ T`: packages a continuous strictly increasing bijection `φ : Icc 0 1 → Icc 0 T`
  with continuous inverse `ψ : Icc 0 T → Icc 0 1`, `φ 0 = 0`, `φ 1 = T`, `a'.pos t = a.pos (φ t)`,
  and `a'.arg s t = a.arg (φ s) (φ t)`.
* `monoSubPassage_of_part_zero`: constructs `MonoSubPassage (boundaryPassage k θ (c.part 0 T))
  (boundaryPassage k θ c) φ T` directly from `N4_3Rep.Phi` and `CurvePartClock.run_Phi` +
  `boundarySecants_unique`!
* `gateArc_iff`, `localArc_iff`, `onSide_iff`, `signed_iff`, `noCommonNear_of_sub`,
  `returning_iff`, `recordCap_segment_reparam` (via `CurvePartClock.ofFun_comp`),
  `recordCap_covers_reparam`, and `recordCap_valid_reparam` transfer ALL `RecordCap` and
  `gateOrder` clauses cleanly between the truncated corridor passages `(a', b')` and the full
  gate passages `(a, b)`!
* `ae_corridorNestSpec_covers`: proves `hcover_one` and `hcover_two` a.s. under `g.steps.law`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. Exact monotone reparameterization `MonoSubPassage` from `Curve.part 0 T` -/

/-- Reparameterizing a `RecordCap`'s time stamps along `(φ₁, φ₂)` when lifting from truncated
corridor passages `(c₁.part 0 T₁, c₂.part 0 T₂)` back to full passages `(c₁, c₂)`. -/
def RecordCap.reparamTimes (R : RecordCap) (φ₁ φ₂ : ℝ → ℝ) : RecordCap :=
  ⟨R.chart, R.arg, φ₁ R.old, φ₂ R.incoming, φ₂ R.finish⟩

/-- Exact monotone time-reparameterization `a' = a ∘ φ` on `unitInterval` onto `Icc 0 T` (`T ∈ Ioc 0 1`). -/
structure MonoSubPassage (a' a : Passage) (φ ψ : ℝ → ℝ) (T : ℝ) : Prop where
  hT : T ∈ Ioc (0 : ℝ) 1
  hI' : a'.I = Ioo 0 1
  hI : a.I = Ioo 0 1
  hoff : a'.offset = a.offset
  hφ0 : φ 0 = 0
  hφ1 : φ 1 = T
  hφ_cont : ContinuousOn φ unitInterval
  hφ_mono : StrictMonoOn φ unitInterval
  hψ_cont : ContinuousOn ψ (Icc 0 T)
  hψ_mono : StrictMonoOn ψ (Icc 0 T)
  hψφ : ∀ t ∈ unitInterval, ψ (φ t) = t
  hφψ : ∀ u ∈ Icc 0 T, φ (ψ u) = u
  hpos : ∀ t ∈ unitInterval, a'.pos t = a.pos (φ t)
  harg : ∀ s t : ℝ, 0 ≤ s → s < t → t < 1 → a'.arg s t = a.arg (φ s) (φ t)

theorem MonoSubPassage.φ_maps {a' a : Passage} {φ ψ : ℝ → ℝ} {T : ℝ}
    (h : MonoSubPassage a' a φ ψ T) : MapsTo φ unitInterval (Icc 0 T) := fun t ht =>
  ⟨h.hφ0 ▸ h.hφ_mono.monotoneOn unitInterval.zero_mem ht ht.1,
   h.hφ1 ▸ h.hφ_mono.monotoneOn ht unitInterval.one_mem ht.2⟩

theorem MonoSubPassage.ψ_maps {a' a : Passage} {φ ψ : ℝ → ℝ} {T : ℝ}
    (h : MonoSubPassage a' a φ ψ T) : MapsTo ψ (Icc 0 T) unitInterval := fun u hu => by
  have hψ0 : ψ 0 = 0 := by rw [← h.hφ0, h.hψφ 0 unitInterval.zero_mem]
  have hψT : ψ T = 1 := by rw [← h.hφ1, h.hψφ 1 unitInterval.one_mem]
  exact ⟨hψ0 ▸ h.hψ_mono.monotoneOn ⟨le_rfl, h.hT.1.le⟩ hu hu.1,
         hψT ▸ h.hψ_mono.monotoneOn hu ⟨h.hT.1.le, le_rfl⟩ hu.2⟩

theorem MonoSubPassage.φ_mem_Ioo {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    φ s ∈ Ioo (0 : ℝ) T :=
  ⟨h.hφ0 ▸ h.hφ_mono unitInterval.zero_mem ⟨hs.1.le, hs.2.le⟩ hs.1,
   h.hφ1 ▸ h.hφ_mono ⟨hs.1.le, hs.2.le⟩ unitInterval.one_mem hs.2⟩

theorem MonoSubPassage.φ_lt_one {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    φ s < 1 :=
  (h.hφ1 ▸ h.hφ_mono ⟨hs0, hs1.le⟩ unitInterval.one_mem hs1).trans_le h.hT.2

theorem MonoSubPassage.φ_tendsto_nhds {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto φ (𝓝 s) (𝓝 (φ s)) :=
  (h.hφ_cont.continuousAt (isOpen_Ioo.mem_nhds hs |> Filter.mem_of_superset · Ioo_subset_Icc_self)).tendsto

theorem MonoSubPassage.ψ_tendsto_nhds {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto ψ (𝓝 (φ s)) (𝓝 s) := by
  have hφs := h.φ_mem_Ioo hs
  have hcont : ContinuousAt ψ (φ s) :=
    h.hψ_cont.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hφs) Ioo_subset_Icc_self)
  simpa [h.hψφ s ⟨hs.1.le, hs.2.le⟩] using hcont.tendsto

/-- For any simple interior curve `c` and `T ∈ Ioc 0 1`, `boundaryPassage k θ (c.part 0 T)`
is a `MonoSubPassage` of `boundaryPassage k θ c` via the clock homeomorphism `N4_3Rep.Phi`! -/
theorem monoSubPassage_of_part_zero {k θ T : ℝ} {c : Curve}
    (hT : T ∈ Ioc (0 : ℝ) 1)
    (hsimp : c.Simple) (h0 : ∃ x : ℝ, c.start = realPt x)
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole)
    (hH : MapsTo c.run (Ioo (0 : ℝ) 1) half) :
    ∃ φ ψ : ℝ → ℝ,
      MonoSubPassage (boundaryPassage k θ (c.part 0 T)) (boundaryPassage k θ c) φ ψ T := by
  let F : ℝ → Sph := fun s => c.run (T * s)
  have hpart_eq : c.part 0 T = Curve.ofFun F :=
    N1_2.ofFun_congr fun s _ => by simp [F, mul_comm]
  have hF_cont : ContinuousOn F unitInterval :=
    (N1_2.continuousOn_run c).comp (continuousOn_const.mul continuousOn_id) fun s hs =>
      ⟨mul_nonneg hT.1.le hs.1, by nlinarith [hs.2, hT.2]⟩
  have hF_inj : InjOn F unitInterval := fun u hu v hv heq => by
    have huT : T * u ∈ unitInterval := ⟨mul_nonneg hT.1.le hu.1, by nlinarith [hu.2, hT.2]⟩
    have hvT : T * v ∈ unitInterval := ⟨mul_nonneg hT.1.le hv.1, by nlinarith [hv.2, hT.2]⟩
    exact mul_left_cancel₀ hT.1.ne' (hsimp huT hvT heq)
  let p : RawCurve := CurvePartClock.rawOf F
  have hp_eq : ∀ u : unitInterval, p u = F u := N1_2.ofFun_spec hF_cont
  have hp_inj : Function.Injective p := fun u v heq => by
    rw [hp_eq u, hp_eq v] at heq
    exact Subtype.ext (hF_inj u.2 v.2 heq)
  have hL : 0 < Curve.clock p 1 :=
    N6_3.clock_pos_of_ne (u := 1) fun h => one_ne_zero (hp_inj h)
  -- `Phi p hL : unitInterval → unitInterval` is continuous, strictly increasing, surjective, fixing `0, 1`!
  have hPhi_inj : Function.Injective (N4_3Rep.Phi p hL) := fun u v heq => by
    rcases le_total u v with huv | hvu
    · by_contra hne
      have hconst := N1_1.const_of_Phi_eq hL huv heq
      have h1 := hconst u ⟨le_rfl, huv⟩
      have h2 := hconst v ⟨huv, le_rfl⟩
      exact hne (hp_inj (h1.trans h2.symm))
    · by_contra hne
      have hconst := N1_1.const_of_Phi_eq hL hvu heq.symm
      have h1 := hconst v ⟨le_rfl, hvu⟩
      have h2 := hconst u ⟨hvu, le_rfl⟩
      exact hne (hp_inj (h2.trans h1.symm))
  let ePhi : unitInterval ≃ₜ unitInterval :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (N4_3Rep.Phi p hL) ⟨hPhi_inj, N4_3Rep.Phi_surj p hL⟩)
      (N4_3Rep.Phi_continuous p hL)
  let φ : ℝ → ℝ := fun t => T * (ePhi.symm (projIcc 0 1 zero_le_one t) : ℝ)
  let ψ : ℝ → ℝ := fun u => (ePhi (projIcc 0 1 zero_le_one (u / T)) : ℝ)
  have hPhi0 : ePhi 0 = 0 := N4_3Rep.Phi_zero p hL
  have hPhi1 : ePhi 1 = 1 := N4_3Rep.Phi_one p hL
  have hePhi_mono : StrictMono ePhi := fun u v huv =>
    lt_of_le_of_ne (N4_3Rep.Phi_mono p hL huv.le) (fun h => huv.ne (ePhi.injective h))
  have hePhi_symm_mono : StrictMono ePhi.symm := fun u v huv => by
    by_contra hge; push_neg at hge
    have h1 := hePhi_mono.monotone hge
    rw [ePhi.apply_symm_apply, ePhi.apply_symm_apply] at h1
    exact not_lt_of_ge h1 huv
  have hφ0 : φ 0 = 0 := by
    have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 := Subtype.ext (projIcc_left zero_le_one)
    have hs0 : ePhi.symm 0 = 0 := ePhi.symm_apply_eq.2 hPhi0.symm
    simp [φ, h0, hs0]
  have hφ1 : φ 1 = T := by
    have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := Subtype.ext (projIcc_right zero_le_one)
    have hs1 : ePhi.symm 1 = 1 := ePhi.symm_apply_eq.2 hPhi1.symm
    simp [φ, h1, hs1]
  have hφ_cont : ContinuousOn φ unitInterval :=
    (continuous_const.mul (continuous_subtype_val.comp (ePhi.symm.continuous.comp continuous_projIcc))).continuousOn
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    (continuous_subtype_val.comp (ePhi.continuous.comp (continuous_projIcc.comp (continuous_id.div_const T)))).continuousOn
  have hφ_mono : StrictMonoOn φ unitInterval := fun u hu v hv huv => by
    have hlt : projIcc 0 1 zero_le_one u < projIcc 0 1 zero_le_one v := by
      change (projIcc 0 1 zero_le_one u : ℝ) < (projIcc 0 1 zero_le_one v : ℝ)
      rw [projIcc_of_mem zero_le_one hu, projIcc_of_mem zero_le_one hv]; exact huv
    exact mul_lt_mul_of_pos_left (hePhi_symm_mono hlt) hT.1
  have hψ_mono : StrictMonoOn ψ (Icc 0 T) := fun u hu v hv huv => by
    have hu' : u / T ∈ unitInterval := ⟨div_nonneg hu.1 hT.1.le, (div_le_one hT.1).2 hu.2⟩
    have hv' : v / T ∈ unitInterval := ⟨div_nonneg hv.1 hT.1.le, (div_le_one hT.1).2 hv.2⟩
    have hlt : projIcc 0 1 zero_le_one (u / T) < projIcc 0 1 zero_le_one (v / T) := by
      change (projIcc 0 1 zero_le_one (u / T) : ℝ) < (projIcc 0 1 zero_le_one (v / T) : ℝ)
      rw [projIcc_of_mem zero_le_one hu', projIcc_of_mem zero_le_one hv']
      exact div_lt_div_of_pos_right huv hT.1
    exact hePhi_mono hlt
  have hψφ : ∀ t ∈ unitInterval, ψ (φ t) = t := fun t ht => by
    have hmul : φ t / T = (ePhi.symm (projIcc 0 1 zero_le_one t) : ℝ) := mul_div_cancel_left₀ _ hT.1.ne'
    have hproj : projIcc 0 1 zero_le_one (φ t / T) = ePhi.symm (projIcc 0 1 zero_le_one t) := by
      rw [hmul, projIcc_val]
    simp only [ψ, hproj, ePhi.apply_symm_apply]
    exact projIcc_of_mem zero_le_one ht
  have hφψ : ∀ u ∈ Icc 0 T, φ (ψ u) = u := fun u hu => by
    have hu' : u / T ∈ unitInterval := ⟨div_nonneg hu.1 hT.1.le, (div_le_one hT.1).2 hu.2⟩
    have hproj : projIcc 0 1 zero_le_one (ψ u) = ePhi (projIcc 0 1 zero_le_one (u / T)) := projIcc_val _ _
    simp only [φ, hproj, ePhi.symm_apply_apply]
    have : (projIcc 0 1 zero_le_one (u / T) : ℝ) = u / T := projIcc_of_mem zero_le_one hu'
    rw [this, mul_div_cancel₀ u hT.1.ne']
  have hrun_eq : ∀ t ∈ unitInterval, (c.part 0 T).run t = c.run (φ t) := fun t ht => by
    let u : unitInterval := ePhi.symm ⟨t, ht⟩
    have hPhi_u : N4_3Rep.Phi p hL u = ⟨t, ht⟩ := ePhi.apply_symm_apply ⟨t, ht⟩
    have h1 := CurvePartClock.run_Phi hF_cont hL u
    rw [← hpart_eq, hPhi_u] at h1
    have hφt : φ t = T * (u : ℝ) := by
      simp only [φ, u]
      have hproj : projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := Subtype.ext (projIcc_of_mem zero_le_one ht)
      rw [hproj]
    rw [hφt]; exact h1
  have hpos_eq : ∀ t ∈ unitInterval,
      (boundaryPassage k θ (c.part 0 T)).pos t = (boundaryPassage k θ c).pos (φ t) := fun t ht => by
    simp only [boundaryPassage, Function.comp_apply, hrun_eq t ht]
  -- Prove `harg` via `boundarySecants_unique`!
  have hspec_c := boundaryPassage_spec (k := k) (θ := θ) hsimp h0 hfin hH
  have hφ_maps : MapsTo φ unitInterval (Icc 0 T) := fun t ht =>
    ⟨hφ0 ▸ hφ_mono.monotoneOn unitInterval.zero_mem ht ht.1,
     hφ1 ▸ hφ_mono.monotoneOn ht unitInterval.one_mem ht.2⟩
  have hφ_lt1 : ∀ t ∈ Ico (0 : ℝ) 1, φ t < 1 := fun t ht =>
    (hφ1 ▸ hφ_mono ⟨ht.1, ht.2.le⟩ unitInterval.one_mem ht.2).trans_le hT.2
  have hφ_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < φ t := fun t ht =>
    hφ0 ▸ hφ_mono unitInterval.zero_mem ⟨ht.1.le, ht.2.le⟩ ht.1
  have hsimp' : (c.part 0 T).Simple := fun u hu v hv heq => by
    rw [hrun_eq u hu, hrun_eq v hv] at heq
    have hφu : φ u ∈ unitInterval := ⟨(hφ_maps hu).1, (hφ_maps hu).2.trans hT.2⟩
    have hφv : φ v ∈ unitInterval := ⟨(hφ_maps hv).1, (hφ_maps hv).2.trans hT.2⟩
    have hφeq := hsimp hφu hφv heq
    rw [← hψφ u hu, ← hψφ v hv, hφeq]
  have h0' : ∃ x : ℝ, (c.part 0 T).start = realPt x := by
    obtain ⟨x, hx⟩ := h0
    refine ⟨x, ?_⟩
    change (c.part 0 T).run 0 = realPt x
    rw [hrun_eq 0 unitInterval.zero_mem, hφ0]; exact hx
  have hfin' : ∀ t ∈ Ico (0 : ℝ) 1, (c.part 0 T).run t ≠ pole := fun t ht => by
    rw [hrun_eq t ⟨ht.1, ht.2.le⟩]
    exact hfin (φ t) ⟨(hφ_maps ⟨ht.1, ht.2.le⟩).1, hφ_lt1 t ht⟩
  have hH' : MapsTo (c.part 0 T).run (Ioo (0 : ℝ) 1) half := fun t ht => by
    rw [hrun_eq t ⟨ht.1.le, ht.2.le⟩]
    exact hH ⟨hφ_pos t ht, hφ_lt1 t ⟨ht.1.le, ht.2⟩⟩
  have hspec' := boundaryPassage_spec (k := k) (θ := θ) hsimp' h0' hfin' hH'
  let a₂ : ℝ → ℝ → ℝ := fun s t => (boundaryPassage k θ c).arg (φ s) (φ t)
  have ha₂_lifted : liftedSecants (Ico 0 1) (boundaryPassage k θ (c.part 0 T)).pos a₂ := by
    refine ⟨?_, ?_⟩
    · have hsc : ContinuousOn (fun p : ℝ × ℝ => (φ p.1, φ p.2)) (secantDomain (Ico 0 1)) :=
        (hφ_cont.comp continuousOn_fst fun p hp => ⟨hp.1.1, hp.1.2.le⟩).prodMk
          (hφ_cont.comp continuousOn_snd fun p hp => ⟨hp.2.1.1, hp.2.1.2.le⟩)
      refine hspec_c.1.1.comp hsc fun p hp =>
        ⟨⟨(hφ_maps ⟨hp.1.1, hp.1.2.le⟩).1, hφ_lt1 p.1 hp.1⟩,
         ⟨(hφ_maps ⟨hp.2.1.1, hp.2.1.2.le⟩).1, hφ_lt1 p.2 hp.2.1⟩,
         hφ_mono ⟨hp.1.1, hp.1.2.le⟩ ⟨hp.2.1.1, hp.2.1.2.le⟩ hp.2.2⟩
    · intro p hp
      have hp' : (φ p.1, φ p.2) ∈ secantDomain (Ico 0 1) :=
        ⟨⟨(hφ_maps ⟨hp.1.1, hp.1.2.le⟩).1, hφ_lt1 p.1 hp.1⟩,
         ⟨(hφ_maps ⟨hp.2.1.1, hp.2.1.2.le⟩).1, hφ_lt1 p.2 hp.2.1⟩,
         hφ_mono ⟨hp.1.1, hp.1.2.le⟩ ⟨hp.2.1.1, hp.2.1.2.le⟩ hp.2.2⟩
      have harg := hspec_c.1.2 (φ p.1, φ p.2) hp'
      rw [hpos_eq p.1 ⟨hp.1.1, hp.1.2.le⟩, hpos_eq p.2 ⟨hp.2.1.1, hp.2.1.2.le⟩]
      exact harg
  have ha₂_prin : ∀ t ∈ Ioo (0 : ℝ) 1,
      a₂ 0 t = ((boundaryPassage k θ (c.part 0 T)).pos t - (boundaryPassage k θ (c.part 0 T)).pos 0).arg :=
    fun t ht => by
      simp only [a₂, hφ0]
      rw [hpos_eq t ⟨ht.1.le, ht.2.le⟩, hpos_eq 0 unitInterval.zero_mem, hφ0]
      exact hspec_c.2 (φ t) ⟨hφ_pos t ht, hφ_lt1 t ⟨ht.1.le, ht.2⟩⟩
  refine ⟨φ, ψ, ⟨hT, rfl, rfl, rfl, hφ0, hφ1, hφ_cont, hφ_mono, hψ_cont, hψ_mono, hψφ, hφψ, hpos_eq, ?_⟩⟩
  intro s t hs hst ht
  exact boundarySecants_unique hspec'.1 hspec'.2 ha₂_lifted ha₂_prin ⟨⟨hs, hst.trans ht⟩, ⟨hs.trans hst.le, ht⟩, hst⟩

/-! ### 2. Exact preservation of all `gateOrder` and `RecordCap` clauses under `MonoSubPassage` -/

theorem MonoSubPassage.gateArc_iff {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    a'.gateArc s ↔ a.gateArc (φ s) := by
  constructor
  · rintro ⟨hs0', _, hinj, hmaps⟩
    have hφs_pos : 0 < φ s := (h.φ_mem_Ioo ⟨hs0', hs1⟩).1
    have hφs_lt1 : φ s < 1 := h.φ_lt_one hs0 hs1
    refine ⟨hφs_pos, hφs_lt1, ?_, ?_⟩
    · intro u hu v hv heq
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans (h.φ_maps ⟨hs0, hs1.le⟩).2⟩
      have hvT : v ∈ Icc 0 T := ⟨hv.1, hv.2.trans (h.φ_maps ⟨hs0, hs1.le⟩).2⟩
      have hψu : ψ u ∈ Icc 0 s :=
        ⟨(h.ψ_maps huT).1, (h.hψφ s ⟨hs0, hs1.le⟩) ▸ h.hψ_mono.monotoneOn huT (h.φ_maps ⟨hs0, hs1.le⟩) hu.2⟩
      have hψv : ψ v ∈ Icc 0 s :=
        ⟨(h.ψ_maps hvT).1, (h.hψφ s ⟨hs0, hs1.le⟩) ▸ h.hψ_mono.monotoneOn hvT (h.φ_maps ⟨hs0, hs1.le⟩) hv.2⟩
      have heq' : a'.pos (ψ u) = a'.pos (ψ v) := by
        rw [h.hpos _ (h.ψ_maps huT), h.hpos _ (h.ψ_maps hvT), h.hφψ u huT, h.hφψ v hvT]; exact heq
      have hψeq := hinj hψu hψv heq'
      rw [← h.hφψ u huT, ← h.hφψ v hvT, hψeq]
    · intro u hu
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.trans (h.φ_maps ⟨hs0, hs1.le⟩).2⟩
      have hψ0 : ψ 0 = 0 := by rw [← h.hφ0, h.hψφ 0 unitInterval.zero_mem]
      have hψu : ψ u ∈ Ioc 0 s :=
        ⟨hψ0 ▸ h.hψ_mono ⟨le_rfl, h.hT.1.le⟩ huT hu.1,
         (h.hψφ s ⟨hs0, hs1.le⟩) ▸ h.hψ_mono.monotoneOn huT (h.φ_maps ⟨hs0, hs1.le⟩) hu.2⟩
      have h1 := hmaps hψu
      rwa [h.hpos _ (h.ψ_maps huT), h.hφψ u huT] at h1
  · rintro ⟨hφ0', _, hinj, hmaps⟩
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 (fun h0 => hφ0'.ne' (h0 ▸ h.hφ0))
    refine ⟨hs_pos, hs1, ?_, ?_⟩
    · intro u hu v hv heq
      have hu1 : u ∈ unitInterval := ⟨hu.1, hu.2.trans hs1.le⟩
      have hv1 : v ∈ unitInterval := ⟨hv.1, hv.2.trans hs1.le⟩
      rw [h.hpos _ hu1, h.hpos _ hv1] at heq
      have hφu : φ u ∈ Icc 0 (φ s) := ⟨(h.φ_maps hu1).1, h.hφ_mono.monotoneOn hu1 ⟨hs0, hs1.le⟩ hu.2⟩
      have hφv : φ v ∈ Icc 0 (φ s) := ⟨(h.φ_maps hv1).1, h.hφ_mono.monotoneOn hv1 ⟨hs0, hs1.le⟩ hv.2⟩
      have hφeq := hinj hφu hφv heq
      rw [← h.hψφ u hu1, ← h.hψφ v hv1, hφeq]
    · intro u hu
      have hu1 : u ∈ unitInterval := ⟨hu.1.le, hu.2.trans hs1.le⟩
      rw [h.hpos _ hu1]
      exact hmaps ⟨h.hφ0 ▸ h.hφ_mono unitInterval.zero_mem hu1 hu.1,
        h.hφ_mono.monotoneOn hu1 ⟨hs0, hs1.le⟩ hu.2⟩

theorem MonoSubPassage.localArc_iff {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    a'.localArc s ↔ a.localArc (φ s) := by
  have hφs := h.φ_mem_Ioo hs
  have hφ_tend := h.φ_tendsto_nhds hs
  have hψ_tend := h.ψ_tendsto_nhds hs
  constructor
  · rintro ⟨d, hd, hIsub, hcont, hinj, hsec⟩
    have hnbhd : ∀ᶠ u in 𝓝 (φ s), u ∈ Ioo 0 T ∧ ψ u ∈ Ioo (s - d) (s + d) :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds hφs)
        (hψ_tend (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩))
    obtain ⟨d', hd', hd'_sub⟩ := Metric.eventually_nhds_iff.1 hnbhd
    let d₁ := d' / 2
    have hd₁ : 0 < d₁ := half_pos hd'
    have hIcc_d₁ : ∀ u ∈ Icc (φ s - d₁) (φ s + d₁), u ∈ Ioo 0 T ∧ ψ u ∈ Icc (s - d) (s + d) := fun u hu => by
      have hdist : dist u (φ s) < d' := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      have h1 := hd'_sub hdist
      exact ⟨h1.1, ⟨h1.2.1.le, h1.2.2.le⟩⟩
    refine ⟨d₁, hd₁, fun u hu => by rw [h.hI]; exact ⟨(hIcc_d₁ u hu).1.1, (hIcc_d₁ u hu).1.2.trans_le h.hT.2⟩, ?_, ?_, ?_⟩
    · have hc := hcont.comp (h.hψ_cont.mono fun u hu => Ioo_subset_Icc_self (hIcc_d₁ u hu).1)
        (fun u hu => (hIcc_d₁ u hu).2)
      refine hc.congr fun u hu => ?_
      have huT := Ioo_subset_Icc_self (hIcc_d₁ u hu).1
      rw [h.hpos _ (h.ψ_maps huT), h.hφψ u huT]
    · intro u hu v hv heq
      have huT := Ioo_subset_Icc_self (hIcc_d₁ u hu).1
      have hvT := Ioo_subset_Icc_self (hIcc_d₁ v hv).1
      have heq' : a'.pos (ψ u) = a'.pos (ψ v) := by
        rw [h.hpos _ (h.ψ_maps huT), h.hpos _ (h.ψ_maps hvT), h.hφψ u huT, h.hφψ v hvT]; exact heq
      have hψeq := hinj (hIcc_d₁ u hu).2 (hIcc_d₁ v hv).2 heq'
      rw [← h.hφψ u huT, ← h.hφψ v hvT, hψeq]
    · refine ⟨?_, ?_⟩
      · have hsm : MapsTo (fun p : ℝ × ℝ => (ψ p.1, ψ p.2))
            (secantDomain (Icc (φ s - d₁) (φ s + d₁))) (secantDomain (Icc (s - d) (s + d))) := fun p hp =>
          ⟨(hIcc_d₁ p.1 hp.1).2, (hIcc_d₁ p.2 hp.2.1).2,
           h.hψ_mono (Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1) (Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1) hp.2.2⟩
        have hc := hsec.1.comp ((h.hψ_cont.comp continuousOn_fst fun p hp => Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1).prodMk
          (h.hψ_cont.comp continuousOn_snd fun p hp => Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1)) hsm
        refine hc.congr fun p hp => ?_
        have hp' := hsm hp
        have h1 := hIsub hp'.1; rw [h.hI'] at h1
        have h2 := hIsub hp'.2.1; rw [h.hI'] at h2
        change a.arg p.1 p.2 = a'.arg (ψ p.1) (ψ p.2)
        rw [h.harg (ψ p.1) (ψ p.2) h1.1.le hp'.2.2 h2.2,
          h.hφψ p.1 (Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1),
          h.hφψ p.2 (Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1)]
      · intro p hp
        have hp' : (ψ p.1, ψ p.2) ∈ secantDomain (Icc (s - d) (s + d)) :=
          ⟨(hIcc_d₁ p.1 hp.1).2, (hIcc_d₁ p.2 hp.2.1).2,
           h.hψ_mono (Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1) (Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1) hp.2.2⟩
        have h1 := hIsub hp'.1; rw [h.hI'] at h1
        have h2 := hIsub hp'.2.1; rw [h.hI'] at h2
        have ha := hsec.2 (ψ p.1, ψ p.2) hp'
        have huT := Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1
        have hvT := Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1
        rw [h.harg (ψ p.1) (ψ p.2) h1.1.le hp'.2.2 h2.2,
          h.hpos _ (h.ψ_maps huT), h.hpos _ (h.ψ_maps hvT), h.hφψ p.1 huT, h.hφψ p.2 hvT] at ha
        exact ha
  · rintro ⟨d, hd, _, hcont, hinj, hsec⟩
    have hnbhd : ∀ᶠ u in 𝓝 s, u ∈ Ioo 0 1 ∧ φ u ∈ Ioo (φ s - d) (φ s + d) :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds hs)
        (hφ_tend (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩))
    obtain ⟨d', hd', hd'_sub⟩ := Metric.eventually_nhds_iff.1 hnbhd
    let d₁ := d' / 2
    have hd₁ : 0 < d₁ := half_pos hd'
    have hIcc_d₁ : ∀ u ∈ Icc (s - d₁) (s + d₁), u ∈ Ioo 0 1 ∧ φ u ∈ Icc (φ s - d) (φ s + d) := fun u hu => by
      have hdist : dist u s < d' := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      have h1 := hd'_sub hdist
      exact ⟨h1.1, ⟨h1.2.1.le, h1.2.2.le⟩⟩
    refine ⟨d₁, hd₁, fun u hu => h.hI'.symm ▸ (hIcc_d₁ u hu).1, ?_, ?_, ?_⟩
    · refine (hcont.comp (h.hφ_cont.mono fun u hu => Ioo_subset_Icc_self (hIcc_d₁ u hu).1)
        (fun u hu => (hIcc_d₁ u hu).2)).congr fun u hu => h.hpos _ (Ioo_subset_Icc_self (hIcc_d₁ u hu).1)
    · intro u hu v hv heq
      have hu1 := Ioo_subset_Icc_self (hIcc_d₁ u hu).1
      have hv1 := Ioo_subset_Icc_self (hIcc_d₁ v hv).1
      rw [h.hpos _ hu1, h.hpos _ hv1] at heq
      have hφeq := hinj (hIcc_d₁ u hu).2 (hIcc_d₁ v hv).2 heq
      rw [← h.hψφ u hu1, ← h.hψφ v hv1, hφeq]
    · refine ⟨?_, ?_⟩
      · have hsm : MapsTo (fun p : ℝ × ℝ => (φ p.1, φ p.2))
            (secantDomain (Icc (s - d₁) (s + d₁))) (secantDomain (Icc (φ s - d) (φ s + d))) := fun p hp =>
          ⟨(hIcc_d₁ p.1 hp.1).2, (hIcc_d₁ p.2 hp.2.1).2,
           h.hφ_mono (Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1) (Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1) hp.2.2⟩
        refine (hsec.1.comp ((h.hφ_cont.comp continuousOn_fst fun p hp => Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1).prodMk
          (h.hφ_cont.comp continuousOn_snd fun p hp => Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1)) hsm).congr fun p hp =>
          h.harg p.1 p.2 (hIcc_d₁ p.1 hp.1).1.1.le hp.2.2 (hIcc_d₁ p.2 hp.2.1).1.2
      · intro p hp
        have h1 := (hIcc_d₁ p.1 hp.1).1; have h2 := (hIcc_d₁ p.2 hp.2.1).1
        rw [h.harg p.1 p.2 h1.1.le hp.2.2 h2.2,
          h.hpos _ (Ioo_subset_Icc_self h1), h.hpos _ (Ioo_subset_Icc_self h2)]
        exact hsec.2 (φ p.1, φ p.2) ⟨(hIcc_d₁ p.1 hp.1).2, (hIcc_d₁ p.2 hp.2.1).2,
          h.hφ_mono (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) hp.2.2⟩

theorem MonoSubPassage.φ_tendsto_gt {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto φ (𝓝[>] s) (𝓝[>] (φ s)) :=
  tendsto_nhdsWithin_iff.2 ⟨(h.φ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)] with u hu1 hu2
    exact h.hφ_mono ⟨hs.1.le, hs.2.le⟩ ⟨hu2.1.le, hu2.2.le⟩ hu1⟩

theorem MonoSubPassage.ψ_tendsto_gt {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto ψ (𝓝[>] (φ s)) (𝓝[>] s) :=
  tendsto_nhdsWithin_iff.2 ⟨(h.ψ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (h.φ_mem_Ioo hs))] with u hu1 hu2
    rw [← h.hψφ s ⟨hs.1.le, hs.2.le⟩]
    exact h.hψ_mono (h.φ_maps ⟨hs.1.le, hs.2.le⟩) ⟨hu2.1.le, hu2.2.le⟩ hu1⟩

theorem MonoSubPassage.φ_tendsto_lt {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto φ (𝓝[<] s) (𝓝[<] (φ s)) :=
  tendsto_nhdsWithin_iff.2 ⟨(h.φ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)] with u hu1 hu2
    exact h.hφ_mono ⟨hu2.1.le, hu2.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hu1⟩

theorem MonoSubPassage.ψ_tendsto_lt {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto ψ (𝓝[<] (φ s)) (𝓝[<] s) :=
  tendsto_nhdsWithin_iff.2 ⟨(h.ψ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (h.φ_mem_Ioo hs))] with u hu1 hu2
    rw [← h.hψφ s ⟨hs.1.le, hs.2.le⟩]
    exact h.hψ_mono ⟨hu2.1.le, hu2.2.le⟩ (h.φ_maps ⟨hs.1.le, hs.2.le⟩) hu1⟩

theorem MonoSubPassage.onSide_iff {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {T₁ T₂ s t : ℝ} {e : Side}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    a'.onSide b' s t e ↔ a.onSide b (φ₁ s) (φ₂ t) e := by
  have hpair_iff : a'.pairedAt b' s t ↔ a.pairedAt b (φ₁ s) (φ₂ t) := by
    unfold Passage.pairedAt
    rw [ha.localArc_iff hs, hb.localArc_iff ht, ha.hpos s ⟨hs.1.le, hs.2.le⟩, hb.hpos t ⟨ht.1.le, ht.2.le⟩]
  have hstr_iff : ∀ f : Flattening, f.straight a' s ↔ f.straight a (φ₁ s) := fun f => by
    unfold Flattening.straight
    rw [ha.hpos s ⟨hs.1.le, hs.2.le⟩]
    constructor
    · rintro ⟨hL, hf0, N, hN, hmono, him⟩
      refine ⟨hL, hf0, Ioo 0 T₁ ∩ ψ₁ ⁻¹' (N ∩ Ioo 0 1),
        Filter.inter_mem (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hs))
          ((ha.ψ_tendsto_nhds hs) (Filter.inter_mem hN (isOpen_Ioo.mem_nhds hs))), ?_, ?_⟩
      · intro u ⟨huT, huN, _⟩ v ⟨hvT, hvN, _⟩ huv
        have hlt := hmono huN hvN (ha.hψ_mono ⟨huT.1.le, huT.2.le⟩ ⟨hvT.1.le, hvT.2.le⟩ huv)
        rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hpos _ (ha.ψ_maps ⟨hvT.1.le, hvT.2.le⟩),
          ha.hφψ u ⟨huT.1.le, huT.2.le⟩, ha.hφψ v ⟨hvT.1.le, hvT.2.le⟩] at hlt
      · intro u ⟨huT, huN, _⟩
        have h1 := him (ψ₁ u) huN
        rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hφψ u ⟨huT.1.le, huT.2.le⟩] at h1
    · rintro ⟨hL, hf0, N, hN, hmono, him⟩
      refine ⟨hL, hf0, Ioo 0 1 ∩ φ₁ ⁻¹' N,
        Filter.inter_mem (isOpen_Ioo.mem_nhds hs) ((ha.φ_tendsto_nhds hs) hN), ?_, ?_⟩
      · intro u ⟨huI, huN⟩ v ⟨hvI, hvN⟩ huv
        rw [ha.hpos _ ⟨huI.1.le, huI.2.le⟩, ha.hpos _ ⟨hvI.1.le, hvI.2.le⟩]
        exact hmono huN hvN (ha.hφ_mono ⟨huI.1.le, huI.2.le⟩ ⟨hvI.1.le, hvI.2.le⟩ huv)
      · intro u ⟨huI, huN⟩
        rw [ha.hpos _ ⟨huI.1.le, huI.2.le⟩]; exact him (φ₁ u) huN
  constructor
  · rintro ⟨hp, f, hsf, hht⟩
    refine ⟨hpair_iff.1 hp, f, (hstr_iff f).1 hsf, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo ht), (hb.ψ_tendsto_nhds ht) hht] with u huT hu1
    unfold Flattening.height at hu1 ⊢
    rwa [hb.hpos _ (hb.ψ_maps ⟨huT.1.le, huT.2.le⟩), hb.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu1
  · rintro ⟨hp, f, hsf, hht⟩
    refine ⟨hpair_iff.2 hp, f, (hstr_iff f).2 hsf, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht, (hb.φ_tendsto_nhds ht) hht] with u huI hu1
    unfold Flattening.height at hu1 ⊢
    rwa [hb.hpos _ ⟨huI.1.le, huI.2.le⟩]

theorem MonoSubPassage.signed_iff {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {T₁ T₂ k s t d : ℝ} {e : Side}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    a'.signed b' k s t e d ↔ a.signed b k (φ₁ s) (φ₂ t) e d := by
  have hpair_iff : a'.pairedAt b' s t ↔ a.pairedAt b (φ₁ s) (φ₂ t) := by
    unfold Passage.pairedAt
    rw [ha.localArc_iff hs, hb.localArc_iff ht, ha.hpos s ⟨hs.1.le, hs.2.le⟩, hb.hpos t ⟨ht.1.le, ht.2.le⟩]
  have hstr_iff : ∀ f : Flattening, f.straight a' s ↔ f.straight a (φ₁ s) := fun f => by
    unfold Flattening.straight
    rw [ha.hpos s ⟨hs.1.le, hs.2.le⟩]
    constructor
    · rintro ⟨hL, hf0, N, hN, hmono, him⟩
      refine ⟨hL, hf0, Ioo 0 T₁ ∩ ψ₁ ⁻¹' (N ∩ Ioo 0 1),
        Filter.inter_mem (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hs))
          ((ha.ψ_tendsto_nhds hs) (Filter.inter_mem hN (isOpen_Ioo.mem_nhds hs))), ?_, ?_⟩
      · intro u ⟨huT, huN, _⟩ v ⟨hvT, hvN, _⟩ huv
        have hlt := hmono huN hvN (ha.hψ_mono ⟨huT.1.le, huT.2.le⟩ ⟨hvT.1.le, hvT.2.le⟩ huv)
        rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hpos _ (ha.ψ_maps ⟨hvT.1.le, hvT.2.le⟩),
          ha.hφψ u ⟨huT.1.le, huT.2.le⟩, ha.hφψ v ⟨hvT.1.le, hvT.2.le⟩] at hlt
      · intro u ⟨huT, huN, _⟩
        have h1 := him (ψ₁ u) huN
        rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hφψ u ⟨huT.1.le, huT.2.le⟩] at h1
    · rintro ⟨hL, hf0, N, hN, hmono, him⟩
      refine ⟨hL, hf0, Ioo 0 1 ∩ φ₁ ⁻¹' N,
        Filter.inter_mem (isOpen_Ioo.mem_nhds hs) ((ha.φ_tendsto_nhds hs) hN), ?_, ?_⟩
      · intro u ⟨huI, huN⟩ v ⟨hvI, hvN⟩ huv
        rw [ha.hpos _ ⟨huI.1.le, huI.2.le⟩, ha.hpos _ ⟨hvI.1.le, hvI.2.le⟩]
        exact hmono huN hvN (ha.hφ_mono ⟨huI.1.le, huI.2.le⟩ ⟨hvI.1.le, hvI.2.le⟩ huv)
      · intro u ⟨huI, huN⟩
        rw [ha.hpos _ ⟨huI.1.le, huI.2.le⟩]; exact him (φ₁ u) huN
  constructor
  · rintro ⟨hp, f, hsf, ⟨hf1, hf2⟩, m, n, ⟨hb1, hb2⟩, hd⟩
    refine ⟨hpair_iff.1 hp, f, (hstr_iff f).1 hsf, ⟨?_, ?_⟩, m, n, ⟨?_, ?_⟩, by rw [← ha.hoff, ← hb.hoff]; exact hd⟩
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo ht)),
        (hb.ψ_tendsto_lt ht) hf1] with u huT hu1
      unfold Flattening.height at hu1 ⊢
      rwa [hb.hpos _ (hb.ψ_maps ⟨huT.1.le, huT.2.le⟩), hb.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu1
    · rw [Filter.frequently_iff] at hf2 ⊢
      intro U hU
      obtain ⟨v, ⟨hvU, hvI⟩, hvp⟩ := hf2 (Filter.inter_mem ((hb.φ_tendsto_lt ht) hU)
        (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)))
      refine ⟨φ₂ v, hvU, ?_⟩
      unfold Flattening.height at hvp ⊢
      rwa [hb.hpos _ ⟨hvI.1.le, hvI.2.le⟩] at hvp
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hs)),
        (ha.ψ_tendsto_gt hs) (Filter.inter_mem hb1 (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs))))] with u huT ⟨hu1, hugt, huI⟩
      unfold Flattening.angle at hu1 ⊢
      rw [ha.harg s (ψ₁ u) hs.1.le hugt huI.2,
        ha.hpos s ⟨hs.1.le, hs.2.le⟩, ha.hpos (ψ₁ u) ⟨huI.1.le, huI.2.le⟩,
        ha.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu1
      exact hu1
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo ht)),
        (hb.ψ_tendsto_lt ht) (Filter.inter_mem hb2 (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht))))] with u huT ⟨hu1, hult, huI⟩
      unfold Flattening.angle at hu1 ⊢
      rw [hb.harg (ψ₂ u) t huI.1.le hult ht.2,
        hb.hpos (ψ₂ u) ⟨huI.1.le, huI.2.le⟩, hb.hpos t ⟨ht.1.le, ht.2.le⟩,
        hb.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu1
      exact hu1
  · rintro ⟨hp, f, hsf, ⟨hf1, hf2⟩, m, n, ⟨hb1, hb2⟩, hd⟩
    refine ⟨hpair_iff.2 hp, f, (hstr_iff f).2 hsf, ⟨?_, ?_⟩, m, n, ⟨?_, ?_⟩, by rw [ha.hoff, hb.hoff]; exact hd⟩
    · filter_upwards [(hb.φ_tendsto_lt ht) hf1, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)] with u hu1 huI
      unfold Flattening.height at hu1 ⊢
      rwa [hb.hpos _ ⟨huI.1.le, huI.2.le⟩]
    · rw [Filter.frequently_iff] at hf2 ⊢
      intro U hU
      obtain ⟨v, ⟨hvU, hvT⟩, hvp⟩ := hf2 (Filter.inter_mem ((hb.ψ_tendsto_lt ht) hU)
        (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo ht))))
      refine ⟨ψ₂ v, hvU, ?_⟩
      unfold Flattening.height at hvp ⊢
      rwa [hb.hpos _ (hb.ψ_maps ⟨hvT.1.le, hvT.2.le⟩), hb.hφψ v ⟨hvT.1.le, hvT.2.le⟩]
    · filter_upwards [(ha.φ_tendsto_gt hs) hb1, self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)]
        with u hu1 hgt huI
      unfold Flattening.angle at hu1 ⊢
      rwa [ha.harg s u hs.1.le hgt huI.2, ha.hpos s ⟨hs.1.le, hs.2.le⟩, ha.hpos u ⟨huI.1.le, huI.2.le⟩]
    · filter_upwards [(hb.φ_tendsto_lt ht) hb2, self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)]
        with u hu1 hlt huI
      unfold Flattening.angle at hu1 ⊢
      rwa [hb.harg u t huI.1.le hlt ht.2, hb.hpos u ⟨huI.1.le, huI.2.le⟩, hb.hpos t ⟨ht.1.le, ht.2.le⟩]

theorem MonoSubPassage.returning_iff {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ} {K : Set ℂ}
    (ha : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    a'.returning s K ↔ a.returning (φ s) K := by
  unfold Passage.returning
  rw [ha.hpos s ⟨hs.1.le, hs.2.le⟩]
  constructor
  · rintro ⟨hm, hev⟩
    refine ⟨hm, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hs)),
      (ha.ψ_tendsto_lt hs) hev] with u huT hu1
    rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu1
  · rintro ⟨hm, hev⟩
    refine ⟨hm, ?_⟩
    filter_upwards [(ha.φ_tendsto_lt hs) hev, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)] with u hu1 huI
    rwa [ha.hpos _ ⟨huI.1.le, huI.2.le⟩]

/-- Exact invariance of `RecordCap.segment` under `MonoSubPassage`, proved via `CurvePartClock.ofFun_comp`! -/
theorem MonoSubPassage.recordCap_segment_reparam {b' b : Passage} {φ₁ φ₂ ψ₂ : ℝ → ℝ} {T₂ : ℝ}
    (hb : MonoSubPassage b' b φ₂ ψ₂ T₂) (R : RecordCap)
    (hinc : 0 ≤ R.incoming) (hfin : R.finish ≤ 1) (hlt : R.incoming < R.finish)
    (hcont : ContinuousOn (fun t => pt (R.chart.inv (b.pos (φ₂ R.incoming + t * (φ₂ R.finish - φ₂ R.incoming)))))
      unitInterval) :
    (R.reparamTimes φ₁ φ₂).segment b = R.segment b' := by
  have hφ_lt : φ₂ R.incoming < φ₂ R.finish :=
    hb.hφ_mono ⟨hinc, hlt.le.trans hfin⟩ ⟨hinc.trans hlt.le, hfin⟩ hlt
  let g_rep : ℝ → ℝ := fun t =>
    (φ₂ (R.incoming + t * (R.finish - R.incoming)) - φ₂ R.incoming) / (φ₂ R.finish - φ₂ R.incoming)
  have hmaps : ∀ t ∈ unitInterval, g_rep t ∈ unitInterval := fun t ht => by
    have ht_in : R.incoming + t * (R.finish - R.incoming) ∈ unitInterval :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hge : φ₂ R.incoming ≤ φ₂ (R.incoming + t * (R.finish - R.incoming)) :=
      hb.hφ_mono.monotoneOn ⟨hinc, hlt.le.trans hfin⟩ ht_in (by nlinarith [ht.1])
    have hle : φ₂ (R.incoming + t * (R.finish - R.incoming)) ≤ φ₂ R.finish :=
      hb.hφ_mono.monotoneOn ht_in ⟨hinc.trans hlt.le, hfin⟩ (by nlinarith [ht.2])
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hcont_g : ContinuousOn g_rep unitInterval :=
    ((hb.hφ_cont.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).sub continuousOn_const).div_const _
  have hmono_g : MonotoneOn g_rep unitInterval := fun t₁ ht₁ t₂ ht₂ h12 => by
    have h1 : R.incoming + t₁ * (R.finish - R.incoming) ∈ unitInterval := ⟨by nlinarith [ht₁.1], by nlinarith [ht₁.2]⟩
    have h2 : R.incoming + t₂ * (R.finish - R.incoming) ∈ unitInterval := ⟨by nlinarith [ht₂.1], by nlinarith [ht₂.2]⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hb.hφ_mono.monotoneOn h1 h2 (by nlinarith)) _) (by linarith)
  have hg0 : g_rep 0 = 0 := by simp [g_rep]
  have hg1 : g_rep 1 = 1 := by simp [g_rep, div_self (sub_pos.2 hφ_lt).ne']
  have hcomp := CurvePartClock.ofFun_comp hcont hmaps hcont_g hmono_g hg0 hg1
  rw [← hcomp]
  symm
  refine N1_2.ofFun_congr fun t ht => ?_
  have ht_in : R.incoming + t * (R.finish - R.incoming) ∈ unitInterval :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have heq : φ₂ R.incoming + g_rep t * (φ₂ R.finish - φ₂ R.incoming) =
      φ₂ (R.incoming + t * (R.finish - R.incoming)) := by
    dsimp [g_rep]; rw [div_mul_cancel₀ _ (sub_pos.2 hφ_lt).ne']; ring
  simp only [RecordCap.segment, RecordCap.reparamTimes, Function.comp_apply, heq, hb.hpos _ ht_in]

theorem MonoSubPassage.recordCap_covers_reparam {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ}
    {T₁ T₂ s t : ℝ}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂) (R : RecordCap)
    (hold : R.old ∈ unitInterval) (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) (hfin : R.finish ∈ unitInterval)
    (hcov : R.covers a' b' s t) :
    (R.reparamTimes φ₁ φ₂).covers a b (φ₁ s) (φ₂ t) := by
  obtain ⟨h1, ⟨h2, h3⟩, heq, hmem⟩ := hcov
  refine ⟨ha.hφ_mono.monotoneOn hold hs h1,
    ⟨hb.hφ_mono.monotoneOn ⟨ht.1.trans' (by linarith [h2] : 0 ≤ R.incoming), h3.le.trans hfin.2⟩ ht h2,
     hb.hφ_mono ht hfin h3⟩, ?_, ?_⟩
  · rw [← ha.hpos s hs, ← hb.hpos t ht]; exact heq
  · rw [← ha.hpos s hs]; exact hmem

theorem MonoSubPassage.recordCap_valid_reparam {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ}
    {T₁ T₂ : ℝ} {e : Side}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂) (R : RecordCap)
    (hval : R.valid e a' b') :
    (R.reparamTimes φ₁ φ₂).valid e a b := by
  obtain ⟨hr2, hlift, ha_old, hb_fin, hinc_ioo, ⟨x, y, hreal, hcal⟩, hmapsH,
    ⟨u, holdu, hau, hdisj, hsub_opp⟩, hsub_e, hball1, hcirc⟩ := hval
  have hold_u : R.old ∈ unitInterval := ⟨ha_old.1.le, ha_old.2.1.le⟩
  have hfin_u : R.finish ∈ unitInterval := ⟨hb_fin.1.le, hb_fin.2.1.le⟩
  have hinc_u : R.incoming ∈ unitInterval := ⟨hinc_ioo.1.le, hinc_ioo.2.le.trans hb_fin.2.1.le⟩
  have hu_u : u ∈ unitInterval := ⟨hau.1.le, hau.2.1.le⟩
  have himg_a : ∀ s₁ s₂ : ℝ, s₁ ∈ unitInterval → s₂ ∈ unitInterval →
      a.pos '' Icc (φ₁ s₁) (φ₁ s₂) = a'.pos '' Icc s₁ s₂ := fun s₁ s₂ h1 h2 => by
    ext w; constructor
    · rintro ⟨r, hr, rfl⟩
      have hrT : r ∈ Icc 0 T₁ := ⟨(ha.φ_maps h1).1.trans hr.1, hr.2.trans (ha.φ_maps h2).2⟩
      have hψr : ψ₁ r ∈ Icc s₁ s₂ :=
        ⟨(ha.hψφ s₁ h1) ▸ ha.hψ_mono.monotoneOn (ha.φ_maps h1) hrT hr.1,
         (ha.hψφ s₂ h2) ▸ ha.hψ_mono.monotoneOn hrT (ha.φ_maps h2) hr.2⟩
      exact ⟨ψ₁ r, hψr, by rw [ha.hpos _ (ha.ψ_maps hrT), ha.hφψ r hrT]⟩
    · rintro ⟨r, hr, rfl⟩
      have hr1 : r ∈ unitInterval := ⟨h1.1.trans hr.1, hr.2.trans h2.2⟩
      exact ⟨φ₁ r, ⟨ha.hφ_mono.monotoneOn h1 hr1 hr.1, ha.hφ_mono.monotoneOn hr1 h2 hr.2⟩, (ha.hpos r hr1).symm⟩
  have himg_a_ioc : ∀ s₁ s₂ : ℝ, s₁ ∈ unitInterval → s₂ ∈ unitInterval →
      a.pos '' Ioc (φ₁ s₁) (φ₁ s₂) = a'.pos '' Ioc s₁ s₂ := fun s₁ s₂ h1 h2 => by
    ext w; constructor
    · rintro ⟨r, hr, rfl⟩
      have hrT : r ∈ Icc 0 T₁ := ⟨(ha.φ_maps h1).1.trans hr.1.le, hr.2.trans (ha.φ_maps h2).2⟩
      have hψr : ψ₁ r ∈ Ioc s₁ s₂ :=
        ⟨(ha.hψφ s₁ h1) ▸ ha.hψ_mono (ha.φ_maps h1) hrT hr.1,
         (ha.hψφ s₂ h2) ▸ ha.hψ_mono.monotoneOn hrT (ha.φ_maps h2) hr.2⟩
      exact ⟨ψ₁ r, hψr, by rw [ha.hpos _ (ha.ψ_maps hrT), ha.hφψ r hrT]⟩
    · rintro ⟨r, hr, rfl⟩
      have hr1 : r ∈ unitInterval := ⟨h1.1.trans hr.1.le, hr.2.trans h2.2⟩
      exact ⟨φ₁ r, ⟨ha.hφ_mono h1 hr1 hr.1, ha.hφ_mono.monotoneOn hr1 h2 hr.2⟩, (ha.hpos r hr1).symm⟩
  have himg_b : ∀ s₁ s₂ : ℝ, s₁ ∈ unitInterval → s₂ ∈ unitInterval →
      b.pos '' Icc (φ₂ s₁) (φ₂ s₂) = b'.pos '' Icc s₁ s₂ := fun s₁ s₂ h1 h2 => by
    ext w; constructor
    · rintro ⟨r, hr, rfl⟩
      have hrT : r ∈ Icc 0 T₂ := ⟨(hb.φ_maps h1).1.trans hr.1, hr.2.trans (hb.φ_maps h2).2⟩
      have hψr : ψ₂ r ∈ Icc s₁ s₂ :=
        ⟨(hb.hψφ s₁ h1) ▸ hb.hψ_mono.monotoneOn (hb.φ_maps h1) hrT hr.1,
         (hb.hψφ s₂ h2) ▸ hb.hψ_mono.monotoneOn hrT (hb.φ_maps h2) hr.2⟩
      exact ⟨ψ₂ r, hψr, by rw [hb.hpos _ (hb.ψ_maps hrT), hb.hφψ r hrT]⟩
    · rintro ⟨r, hr, rfl⟩
      have hr1 : r ∈ unitInterval := ⟨h1.1.trans hr.1, hr.2.trans h2.2⟩
      exact ⟨φ₂ r, ⟨hb.hφ_mono.monotoneOn h1 hr1 hr.1, hb.hφ_mono.monotoneOn hr1 h2 hr.2⟩, (hb.hpos r hr1).symm⟩
  have himg_b_ico : ∀ s₁ s₂ : ℝ, s₁ ∈ unitInterval → s₂ ∈ unitInterval →
      b.pos '' Ico (φ₂ s₁) (φ₂ s₂) = b'.pos '' Ico s₁ s₂ := fun s₁ s₂ h1 h2 => by
    ext w; constructor
    · rintro ⟨r, hr, rfl⟩
      have hrT : r ∈ Icc 0 T₂ := ⟨(hb.φ_maps h1).1.trans hr.1, hr.2.le.trans (hb.φ_maps h2).2⟩
      have hψr : ψ₂ r ∈ Ico s₁ s₂ :=
        ⟨(hb.hψφ s₁ h1) ▸ hb.hψ_mono.monotoneOn (hb.φ_maps h1) hrT hr.1,
         (hb.hψφ s₂ h2) ▸ hb.hψ_mono hrT (hb.φ_maps h2) hr.2⟩
      exact ⟨ψ₂ r, hψr, by rw [hb.hpos _ (hb.ψ_maps hrT), hb.hφψ r hrT]⟩
    · rintro ⟨r, hr, rfl⟩
      have hr1 : r ∈ unitInterval := ⟨h1.1.trans hr.1, hr.2.le.trans h2.2⟩
      exact ⟨φ₂ r, ⟨hb.hφ_mono.monotoneOn h1 hr1 hr.1, hb.hφ_mono hr1 h2 hr.2⟩, (hb.hpos r hr1).symm⟩
  refine ⟨hr2, hlift, (ha.gateArc_iff ha_old.1.le ha_old.2.1).1 ha_old,
    (hb.gateArc_iff hb_fin.1.le hb_fin.2.1).1 hb_fin,
    ⟨hb.hφ0 ▸ hb.hφ_mono unitInterval.zero_mem hinc_u hinc_ioo.1, hb.hφ_mono hinc_u hfin_u hinc_ioo.2⟩,
    ?_, hmapsH, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hVr, hVc, hVi, hVd, hVL, hfa0, hfb0, htx, hty, hfx, hfy⟩ := hreal
    have hold_ioo : R.old ∈ Ioo (0 : ℝ) 1 := ⟨ha_old.1, ha_old.2.1⟩
    have hinc_ioo1 : R.incoming ∈ Ioo (0 : ℝ) 1 := ⟨hinc_ioo.1, hinc_ioo.2.trans hb_fin.2.1⟩
    refine ⟨x ∘ ψ₁, y ∘ ψ₂,
      ⟨hVr, hVc, hVi, hVd, hVL, hfa0.trans (ha.hpos R.old hold_u), hfb0.trans (hb.hpos R.incoming hinc_u),
       htx.comp (ha.ψ_tendsto_gt hold_ioo), hty.comp (hb.ψ_tendsto_lt hinc_ioo1), ?_, ?_⟩, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hold_ioo)),
        (ha.ψ_tendsto_gt hold_ioo) hfx] with r hrT ⟨hr1, hr2'⟩
      exact ⟨hr1, hr2'.trans (by rw [ha.hpos _ (ha.ψ_maps ⟨hrT.1.le, hrT.2.le⟩), ha.hφψ r ⟨hrT.1.le, hrT.2.le⟩])⟩
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo hinc_ioo1)),
        (hb.ψ_tendsto_lt hinc_ioo1) hfy] with r hrT ⟨hr1, hr2'⟩
      exact ⟨hr1, hr2'.trans (by rw [hb.hpos _ (hb.ψ_maps ⟨hrT.1.le, hrT.2.le⟩), hb.hφψ r ⟨hrT.1.le, hrT.2.le⟩])⟩
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo hinc_ioo1)),
        (hb.ψ_tendsto_lt hinc_ioo1) (Filter.inter_mem hcal (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hinc_ioo1))))] with v hvT ⟨hv1, hvlt, hvI⟩
      have harg_eq : b'.arg (ψ₂ v) R.incoming = b.arg v (φ₂ R.incoming) := by
        rw [hb.harg (ψ₂ v) R.incoming hvI.1.le hvlt hinc_ioo1.2, hb.hφψ v ⟨hvT.1.le, hvT.2.le⟩]
      rwa [← harg_eq]
  · refine ⟨φ₁ u, ha.hφ_mono hold_u hu_u holdu, (ha.gateArc_iff hau.1.le hau.2.1).1 hau, ?_, ?_⟩
    · rw [← ha.hφ0, himg_a 0 u unitInterval.zero_mem hu_u, ← hb.hφ0, himg_b 0 R.incoming unitInterval.zero_mem hinc_u]
      exact hdisj
    · rw [himg_a_ioc R.old u hold_u hu_u]; exact hsub_opp
  · rw [← hb.hφ0, himg_b_ico 0 R.incoming unitInterval.zero_mem hinc_u]; exact hsub_e
  · intro t ht
    have htT : t ∈ Icc 0 T₂ := ⟨(hb.φ_maps hinc_u).1.trans ht.1, ht.2.le.trans (hb.φ_maps hfin_u).2⟩
    have hψt : ψ₂ t ∈ Ico R.incoming R.finish :=
      ⟨(hb.hψφ R.incoming hinc_u) ▸ hb.hψ_mono.monotoneOn (hb.φ_maps hinc_u) htT ht.1,
       (hb.hψφ R.finish hfin_u) ▸ hb.hψ_mono htT (hb.φ_maps hfin_u) ht.2⟩
    have h1 := hball1 (ψ₂ t) hψt
    rwa [hb.hpos _ (hb.ψ_maps htT), hb.hφψ t htT] at h1
  · rwa [← hb.hpos R.finish hfin_u]

/-- If `(a', b')` share no nontrivial subarc (`∀ u₁ < u₂ ∈ Ioo 0 1, ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1`)
and `b.pos` is continuous & injective on `Ico 0 1`, then `a.noCommonNear b (φ₁ s) (φ₂ t)` holds! -/
theorem MonoSubPassage.noCommonNear_of_noCommonSubarc {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ}
    {T₁ T₂ s t : ℝ}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂)
    (ha_cont : ContinuousOn a.pos (Ioo 0 1)) (hb_cont : ContinuousOn b.pos (Ico 0 1))
    (hb_inj : InjOn b.pos (Ico 0 1))
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hno : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
      ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1) :
    a.noCommonNear b (φ₁ s) (φ₂ t) := by
  have hφs := ha.φ_mem_Ioo hs
  have hφt := hb.φ_mem_Ioo ht
  refine ⟨Ioo 0 T₁, isOpen_Ioo.mem_nhds hφs, Ioo 0 T₂, isOpen_Ioo.mem_nhds hφt, ?_⟩
  intro p' hp' q' hq' hsame
  obtain ⟨u, huI, v, hvI, hpu, hqv, hpiece⟩ := hsame
  rw [ha.hI] at huI; rw [hb.hI] at hvI
  -- `a.piece p' u = b.piece q' v` implies `a.pos p' = b.pos q'` (from `start`!) and `a.pos '' Icc p' u = b.pos '' Icc q' v`!
  have hca : ContinuousOn (fun x : ℝ => pt (a.pos (p' + (u - p') * x))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (ha_cont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun x hx => ⟨by nlinarith [hp'.1, hpu, hx.1], by nlinarith [huI.2, hpu, hx.2]⟩)
  have hcb : ContinuousOn (fun x : ℝ => pt (b.pos (q' + (v - q') * x))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      ((hb_cont.mono Ioo_subset_Ico_self).comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun x hx => ⟨by nlinarith [hq'.1, hqv, hx.1], by nlinarith [hvI.2, hqv, hx.2]⟩)
  have htr_eq : (a.piece p' u).trace = (b.piece q' v).trace := congrArg Curve.trace hpiece
  rw [Passage.piece, Passage.piece, N5_2.trace_ofFun hca, N5_2.trace_ofFun hcb] at htr_eq
  -- Compactness of `b.pos '' Icc ((q' + T₂) / 2) v` (disjoint from `b.pos q' = a.pos p'`)!
  have hstart_eq : a.pos p' = b.pos q' := by
    have hs1 : (a.piece p' u).start = pt (a.pos p') := by
      -- `a.piece p' u = Curve.ofFun F` has `start = F 0 = pt (a.pos p')`!
      have h1 := N37_3Mu.gArc_start (F := fun x => a.pos (p' + (u - p') * projIcc 0 1 zero_le_one x))
        ((ha_cont.mono fun x hx => ⟨by nlinarith [hp'.1, hpu, hx.1], by nlinarith [huI.2, hpu, hx.2]⟩).comp_continuous
          (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)))
          fun x => ⟨by nlinarith [hp'.1, hpu, (projIcc 0 1 zero_le_one x).2.1],
                    by nlinarith [huI.2, hpu, (projIcc 0 1 zero_le_one x).2.2]⟩)
      have h2 : a.piece p' u = Curve.ofFun (pt ∘ fun x => a.pos (p' + (u - p') * projIcc 0 1 zero_le_one x)) :=
        N1_2.ofFun_congr fun x hx => by simp [projIcc_of_mem zero_le_one hx]
      rw [h2, h1]; simp [projIcc_left zero_le_one]
    have hs2 : (b.piece q' v).start = pt (b.pos q') := by
      have h1 := N37_3Mu.gArc_start (F := fun x => b.pos (q' + (v - q') * projIcc 0 1 zero_le_one x))
        (((hb_cont.mono Ioo_subset_Ico_self).mono fun x hx => ⟨by nlinarith [hq'.1, hqv, hx.1], by nlinarith [hvI.2, hqv, hx.2]⟩).comp_continuous
          (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)))
          fun x => ⟨by nlinarith [hq'.1, hqv, (projIcc 0 1 zero_le_one x).2.1],
                    by nlinarith [hvI.2, hqv, (projIcc 0 1 zero_le_one x).2.2]⟩)
      have h2 : b.piece q' v = Curve.ofFun (pt ∘ fun x => b.pos (q' + (v - q') * projIcc 0 1 zero_le_one x)) :=
        N1_2.ofFun_congr fun x hx => by simp [projIcc_of_mem zero_le_one hx]
      rw [h2, h1]; simp [projIcc_left zero_le_one]
    exact OnePoint.coe_injective (hs1.symm.trans ((congrArg Curve.start hpiece).trans hs2))
  let q_mid := min v ((q' + T₂) / 2)
  have hq_mid_gt : q' < q_mid := lt_min hqv (by linarith [hq'.2])
  have hq_mid_leT : q_mid ≤ T₂ := (min_le_right _ _).trans (by linarith [hq'.2])
  have hK_cl : IsClosed (b.pos '' Icc q_mid v) :=
    (isCompact_Icc.image_of_continuousOn (hb_cont.mono fun y hy =>
      ⟨(hq'.1.trans hq_mid_gt).le.trans hy.1, hy.2.trans_lt hvI.2⟩)).isClosed
  have hnot_K : a.pos p' ∉ b.pos '' Icc q_mid v := by
    rintro ⟨y, hy, hy_eq⟩
    rw [hstart_eq] at hy_eq
    have heq := hb_inj ⟨(hq'.1.trans hq_mid_gt).le.trans hy.1, hy.2.trans_lt hvI.2⟩
      ⟨hq'.1.le, hq'.2.trans_le hb.hT.2⟩ hy_eq
    linarith [hy.1]
  have ha_cont_p' : ContinuousAt a.pos p' :=
    ha_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨hp'.1, hp'.2.trans_le ha.hT.2⟩)
  have hev_notK : ∀ᶠ r in 𝓝 p', a.pos r ∉ b.pos '' Icc q_mid v :=
    ha_cont_p'.tendsto (hK_cl.isOpen_compl.mem_nhds hnot_K)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1 hev_notK
  let u₁ := min (min u T₁) (p' + δ / 2)
  have hu₁_gt : p' < u₁ := lt_min (lt_min hpu hp'.2) (by linarith)
  have hu₁_ltT : u₁ ≤ T₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hψp' : ψ₁ p' ∈ Ioo (0 : ℝ) 1 := by
    have hψ0 : ψ₁ 0 = 0 := by rw [← ha.hφ0, ha.hψφ 0 unitInterval.zero_mem]
    have hψT : ψ₁ T₁ = 1 := by rw [← ha.hφ1, ha.hψφ 1 unitInterval.one_mem]
    exact ⟨hψ0 ▸ ha.hψ_mono ⟨le_rfl, ha.hT.1.le⟩ ⟨hp'.1.le, hp'.2.le⟩ hp'.1,
           hψT ▸ ha.hψ_mono ⟨hp'.1.le, hp'.2.le⟩ ⟨ha.hT.1.le, le_rfl⟩ hp'.2⟩
  let u₂ := (p' + u₁) / 2
  have hu₂_gt : p' < u₂ := by linarith
  have hu₂_lt : u₂ < u₁ := by linarith
  have hψu₂ : ψ₁ u₂ ∈ Ioo (0 : ℝ) 1 := by
    have hψ0 : ψ₁ 0 = 0 := by rw [← ha.hφ0, ha.hψφ 0 unitInterval.zero_mem]
    have hψT : ψ₁ T₁ = 1 := by rw [← ha.hφ1, ha.hψφ 1 unitInterval.one_mem]
    exact ⟨hψ0 ▸ ha.hψ_mono ⟨le_rfl, ha.hT.1.le⟩ ⟨(hp'.1.trans hu₂_gt).le, (hu₂_lt.le.trans hu₁_ltT)⟩ (hp'.1.trans hu₂_gt),
           hψT ▸ ha.hψ_mono ⟨(hp'.1.trans hu₂_gt).le, (hu₂_lt.le.trans hu₁_ltT)⟩ ⟨ha.hT.1.le, le_rfl⟩ (hu₂_lt.trans_le hu₁_ltT)⟩
  have hψ_lt : ψ₁ p' < ψ₁ u₂ := ha.hψ_mono ⟨hp'.1.le, hp'.2.le⟩ ⟨(hp'.1.trans hu₂_gt).le, hu₂_lt.le.trans hu₁_ltT⟩ hu₂_gt
  obtain ⟨r, hr_ioo, hr_not⟩ := hno (ψ₁ p') hψp' (ψ₁ u₂) hψu₂ hψ_lt
  apply hr_not
  have hr1 : r ∈ unitInterval := ⟨(hψp'.1.trans hr_ioo.1).le, (hr_ioo.2.trans hψu₂.2).le⟩
  have hφr_gt : p' < φ₁ r := ha.hφψ p' ⟨hp'.1.le, hp'.2.le⟩ ▸ ha.hφ_mono ⟨hψp'.1.le, hψp'.2.le⟩ hr1 hr_ioo.1
  have hφr_lt : φ₁ r < u₂ := ha.hφψ u₂ ⟨(hp'.1.trans hu₂_gt).le, hu₂_lt.le.trans hu₁_ltT⟩ ▸ ha.hφ_mono hr1 ⟨hψu₂.1.le, hψu₂.2.le⟩ hr_ioo.2
  have hφr_le_u : φ₁ r ≤ u := hφr_lt.le.trans (hu₂_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hlam : (φ₁ r - p') / (u - p') ∈ unitInterval :=
    ⟨(div_pos (by linarith) (by linarith)).le, (div_le_one (by linarith)).2 (by linarith)⟩
  have hmem_a : pt (a.pos (φ₁ r)) ∈ (fun x => pt (a.pos (p' + (u - p') * x))) '' unitInterval :=
    ⟨(φ₁ r - p') / (u - p'), hlam, by congr 1; field_simp [(sub_pos.2 hpu).ne']; ring⟩
  rw [htr_eq] at hmem_a
  obtain ⟨y, hy, hy_eq⟩ := hmem_a
  let q_r := q' + (v - q') * y
  have hqr_eq : b.pos q_r = a.pos (φ₁ r) := OnePoint.coe_injective hy_eq
  have hqr_le_v : q_r ≤ v := by dsimp [q_r]; nlinarith [hy.2]
  have hqr_ge_q' : q' ≤ q_r := by dsimp [q_r]; nlinarith [hy.1]
  have hqr_lt_mid : q_r < q_mid := by
    by_contra hge; push_neg at hge
    have hdist : dist (φ₁ r) p' < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hφr_gt)]
      have hle_δ : u₁ ≤ p' + δ / 2 := min_le_right _ _
      linarith
    exact hδ_sub hdist ⟨q_r, ⟨hge, hqr_le_v⟩, hqr_eq⟩
  have hqr_T : q_r ∈ Icc 0 T₂ := ⟨hq'.1.le.trans hqr_ge_q', hqr_lt_mid.le.trans hq_mid_leT⟩
  refine ⟨ψ₂ q_r, hb.ψ_maps hqr_T, ?_⟩
  rw [hb.hpos _ (hb.ψ_maps hqr_T), hb.hφψ q_r hqr_T, hqr_eq, ← ha.hpos r hr1]

/-! ### 3. Almost-sure countable corridor covering (`hcover_one`, `hcover_two`) on `g.steps.law` -/

theorem ae_corridorNestSpec_covers {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) (hδ : 0 < δ_col) :
    (∀ᵐ h ∂g.steps.law, ∀ q ∈ (g.first k h).gateContacts (g.second k h),
      ∃ p : CorridorNestSpec g δ_col, p.captures (g.first k h) (g.second k h) q) ∧
    (∀ᵐ h ∂g.steps.law, ∀ q₁ ∈ (g.first k h).gateContacts (g.second k h),
      ∀ q₂ ∈ (g.first k h).gateContacts (g.second k h),
        ∃ p : CorridorNestSpec g δ_col,
          p.captures (g.first k h) (g.second k h) q₁ ∧ p.captures (g.first k h) (g.second k h) q₂) := by
  have hsimp := ae_steps_line_simple hk hg.1
  have htwo : ∀ᵐ h ∂g.steps.law, ∀ q₁ ∈ (g.first k h).gateContacts (g.second k h),
      ∀ q₂ ∈ (g.first k h).gateContacts (g.second k h),
        ∃ p : CorridorNestSpec g δ_col,
          p.captures (g.first k h) (g.second k h) q₁ ∧ p.captures (g.first k h) (g.second k h) q₂ := by
    filter_upwards [hsimp] with h ⟨h1, h2⟩ q₁ hq₁ q₂ hq₂
    have ha_cont : ContinuousOn (g.first k h).pos (Icc 0 (max q₁.1 q₂.1)) := fun u hu => by
      have hsub : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt (max_lt hq₁.1.2.1 hq₂.1.2.1)⟩
      have hfin : (g.steps.line k g.x g.α h).run u ≠ pole := h1.2.2.1 u hsub
      exact ((N4_5.continuousAt_value hfin).comp
        (N1_2.continuousOn_run (g.steps.line k g.x g.α h) u ⟨hsub.1, hsub.2.le⟩)).mono
          (fun v hv => ⟨hv.1, hv.2.trans (max_lt hq₁.1.2.1 hq₂.1.2.1).le⟩)
    have hb_cont : ContinuousOn (g.second k h).pos (Icc 0 (max q₁.2 q₂.2)) := fun v hv => by
      have hsub : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt (max_lt hq₁.2.1.2.1 hq₂.2.1.2.1)⟩
      have hfin : (g.steps.line k g.y g.β h).run v ≠ pole := h2.2.2.1 v hsub
      exact ((N4_5.continuousAt_value hfin).comp
        (N1_2.continuousOn_run (g.steps.line k g.y g.β h) v ⟨hsub.1, hsub.2.le⟩)).mono
          (fun w hw => ⟨hw.1, hw.2.trans (max_lt hq₁.2.1.2.1 hq₂.2.1.2.1).le⟩)
    have ha0 : (g.first k h).pos 0 = (g.x : ℂ) := by
      change value ((g.steps.line k g.x g.α h).start) = (g.x : ℂ)
      rw [h1.2.1]; rfl
    have hb0 : (g.second k h).pos 0 = (g.y : ℂ) := by
      change value ((g.steps.line k g.y g.β h).start) = (g.y : ℂ)
      rw [h2.2.1]; rfl
    have haH : ∀ u ∈ Ioc (0 : ℝ) (max q₁.1 q₂.1), (g.first k h).pos u ∈ H := fun u hu => by
      rcases le_total q₁.1 q₂.1 with hle | hle
      · rw [max_eq_right hle] at hu; exact hq₂.1.2.2.2 hu
      · rw [max_eq_left hle] at hu; exact hq₁.1.2.2.2 hu
    have hbH : ∀ v ∈ Ioc (0 : ℝ) (max q₁.2 q₂.2), (g.second k h).pos v ∈ H := fun v hv => by
      rcases le_total q₁.2 q₂.2 with hle | hle
      · rw [max_eq_right hle] at hv; exact hq₂.2.1.2.2.2 hv
      · rw [max_eq_left hle] at hv; exact hq₁.2.1.2.2.2 hv
    exact exists_corridorNestSpec_covering_pair hδ hg.1.2.1 ha_cont hb_cont ha0 hb0 haH hbH
      hq₁.1.1.le hq₁.2.1.1.le
  refine ⟨htwo.mono fun h hh q hq => ?_, htwo⟩
  obtain ⟨p, hp, _⟩ := hh q hq q hq
  exact ⟨p, hp⟩

end IGBlueprint.Lib.N27_4
