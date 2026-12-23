import IGBlueprint.Lib.N46_2FinCnd

/-!
# Node 46.2: a good sight has the projection test (`TestStep`)

`Frame`: measurable versions of the event, the record and the domain of one label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5FinPrj (cmb T_cmb rem_eq)

variable {p : Seed} {S : Sight p}

/-- Measurable versions of one label. -/
structure Frame (S : Sight p) (i : ℕ) where
  E : Set (WPField p.r)
  Z : WPField p.r → Rec
  u : Rec → Window
  mE : MeasurableSet E
  mZ : Measurable Z
  mu : Measurable u
  ev : ∀ᵐ g ∂wpField p.r, g ∈ E ↔ g ∈ S.E i
  ok : ∀ᵐ g ∂wpField p.r, g ∈ S.E i → Z g = S.Z i g ∧ u (Z g) = S.U i g ∧ Site (S.U i g)

theorem Sight.Good.frame (h : S.Good) (i : ℕ) : Nonempty (Frame S i) := by
  obtain ⟨E, mE, hE⟩ := h.event i
  obtain ⟨hZ, u, mu, hu⟩ := h.dom i
  refine ⟨⟨E, hZ.mk _, u, mE, hZ.measurable_mk, mu, hE.symm.mem_iff, ?_⟩⟩
  filter_upwards [(ae_restrict_iff'₀ (h.event i)).1 hZ.ae_eq_mk, (ae_restrict_iff'₀ (h.event i)).1 hu,
    (ae_restrict_iff'₀ (h.event i)).1 (h.site i)] with g h1 h2 h3 hg
  exact ⟨(h1 hg).symm, by rw [← h1 hg]; exact h2 hg, h3 hg⟩

namespace Frame

variable {i : ℕ} (F : Frame S i)

/-- The pinned section, as a measurable function. -/
def fld (g : WPField p.r) : PlaneField := pinnedOf p.r (F.u (F.Z g), g.rep)

theorem measurable_fld (hr : 0 < p.r) : Measurable F.fld :=
  measurable_pinnedOf.comp ((F.mu.comp F.mZ).prodMk (N21_2Fin.measurable_rep hr))

theorem fld_eq (hr : 0 < p.r) : ∀ᵐ g ∂wpField p.r, g ∈ S.E i → F.fld g = S.f i g := by
  filter_upwards [F.ok] with g h hg
  obtain ⟨-, h2, h3⟩ := h hg
  unfold fld Sight.f
  rw [h2, pinned_eq hr h3]; rfl

/-- What a test function in the domain does. -/
theorem moves (hr : 0 < p.r) (h : S.Good) (ψ : PlaneTest) : ∀ᵐ g ∂wpField p.r, g ∈ F.E → tsupport ψ ⊆ points (F.u (F.Z g)) →
    add ψ g ∈ F.E ∧ F.Z (add ψ g) = F.Z g ∧ F.fld (add ψ g) = F.fld g + regular ⊤ ψ := by
  filter_upwards [F.ev, F.ok, ae_add hr ψ F.ev, ae_add hr ψ F.ok, h.inv i ψ] with g h1 h2 h3 h4 h5 hg hψ
  have hE := h1.1 hg
  obtain ⟨a1, a2, a3⟩ := h2 hE
  rw [a2] at hψ
  obtain ⟨b1, b2⟩ := h5 hE hψ
  obtain ⟨c1, c2, c3⟩ := h4 b1
  have hZ : F.Z (add ψ g) = F.Z g := by rw [c1, b2, a1]
  refine ⟨h3.2 b1, hZ, ?_⟩
  unfold fld
  rw [hZ, a2]
  show pinnedAt p.r _ _ = pinnedAt p.r _ _ + _
  exact pinnedAt_add hr (good_pin a3).1 (off_disk a3 hψ) g

end Frame

theorem tests_meas {n : ℕ} (v : Fin n → PlaneTest) : MeasurableSet {B : Window | ∀ j, tsupport (v j) ⊆ points B} := by
  rw [show {B : Window | ∀ j, tsupport (v j) ⊆ points B} = ⋂ j, {B : Window | tsupport (v j) ⊆ points B} by ext; simp]
  exact MeasurableSet.iInter fun j => N2_3.measurableSet_subset_window (v j).hasCompactSupport.isCompact

theorem measurable_rem {n : ℕ} (v : Fin n → PlaneTest) : Measurable (remainder v 0 : PlaneField → PlaneField) := by
  refine N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [rem_eq]
  exact (N25_2.measurable_eval φ).sub (Finset.measurable_sum _ fun j _ => (N25_2.measurable_eval _).mul_const _)

theorem mass_dir (ψ : PlaneTest) : mass (dirTest ψ) = 0 := by
  rw [N34_5FinPrj.dir_cm]; exact N22_1Fin.mass_lapT (N34_5FinPrj.dz ψ)

/-- **`TestStep`.** -/
theorem testStep : TestStep := by
  intro p hp S hS i
  have hr := N21_2.seed_r_pos hp
  have hW := (N22_1Fin.isWPField_wpField hr).1
  obtain ⟨F⟩ := hS.frame i
  have hE := hS.event i
  have hf : ∀ᵐ g ∂S.law i, S.f i g = F.fld g :=
    (ae_restrict_iff'₀ hE).2 ((F.fld_eq hr).mono fun g h hg => (h hg).symm)
  have hZ : ∀ᵐ g ∂S.law i, S.Z i g = F.Z g := (ae_restrict_iff'₀ hE).2 (F.ok.mono fun g h hg => (h hg).1.symm)
  have hU : ∀ᵐ g ∂S.law i, S.U i g = F.u (F.Z g) := (ae_restrict_iff'₀ hE).2 (F.ok.mono fun g h hg => (h hg).2.1.symm)
  refine ⟨⟨F.fld, F.measurable_fld hr, hf⟩, fun n v hv u => ?_⟩
  dsimp only
  let Ψ : WPField p.r → Prop × Rec × PlaneField := fun g => (g ∈ F.E, F.Z g, remainder v 0 (F.fld g))
  have hΨ : Measurable Ψ := (measurableSet_setOfPred.1 F.mE : Measurable fun g => g ∈ F.E).prodMk
    (F.mZ.prodMk ((measurable_rem v).comp (F.measurable_fld hr)))
  let K : Set (Prop × Rec × PlaneField) := {q | q.1} ∩ {q | ∀ j, tsupport (v j) ⊆ points (F.u q.2.1)}
  have hK : MeasurableSet K := (measurableSet_setOfPred.2 measurable_fst).inter
    ((F.mu.comp (measurable_fst.comp measurable_snd)) (tests_meas v))
  have hinv : ∀ s : ℝ, ∀ᵐ g ∂wpField p.r, Ψ g ∈ K → Ψ (add (s • cmb v u) g) = Ψ g := fun s => by
    have e : s • cmb v u = cmb v (s • u) := by
      unfold cmb; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
    rw [e]
    filter_upwards [F.moves hr hS (cmb v (s • u))] with g h hg
    obtain ⟨h1, h2, h3⟩ := h hg.1 (tsupport_cmb hg.2 _)
    show ((_ ∈ F.E : Prop), F.Z _, remainder v 0 (F.fld _)) = ((g ∈ F.E : Prop), F.Z g, remainder v 0 (F.fld g))
    rw [h2, h3, rem_add hv, eq_true h1, eq_true (show g ∈ F.E from hg.1)]
  have hT : Known (S.law i) (readSigma (S.law i) (S.Z i)) {g | ∀ j, tsupport (v j) ⊆ S.A i g} := by
    refine IGBlueprint.Lib.N34_5FinPrj.known_congr (mem_read (hS.dom i).1 (F.mu (tests_meas v))) ?_
    filter_upwards [hZ, hU] with g h1 h2
    show (∀ j, tsupport (v j) ⊆ points (S.U i g)) ↔ ∀ j, tsupport (v j) ⊆ points (F.u (S.Z i g))
    rw [h1, h2]
  have h := cond_abs (K := readSigma (S.law i) (S.Z i) ⊔ readSigma (S.law i) (remainder v 0 ∘ S.f i)) hE
    (Ψ := Ψ) hK (F.ev.mono fun g h hg => h.1 hg.1) (int_crd hr (cmb v u)) (c := charGaussian 0 (enr (cmb v u)))
    (fun B hB hBK => cm_cond hr hΨ hinv hB hBK) (sup_le (N32_3FinSp.sig_le _) (N32_3FinSp.sig_le _))
    (sup_known (read_known (measurable_fst.comp measurable_snd) hZ)
      (read_known (measurable_snd.comp measurable_snd) (hf.mono fun g h => congrArg (remainder v 0) h)))
    (T := {g | ∀ j, tsupport (v j) ⊆ S.A i g}) (hT.imp fun C hC => ⟨le_sup_left (α := MeasurableSpace _) _ hC.1, hC.2⟩)
    ((ae_restrict_iff'₀ hE).2 (by
      filter_upwards [F.ev, F.ok] with g h1 h2 hg
      have h3 : (g ∈ F.E : Prop) := h1.2 hg
      show (∀ j, tsupport (v j) ⊆ points (S.U i g)) ↔ (g ∈ F.E) ∧ ∀ j, tsupport (v j) ⊆ points (F.u (F.Z g))
      rw [(h2 hg).2.1]; exact ⟨fun h => ⟨h3, h⟩, fun h => h.2⟩))
    (Y' := fun g => cis (∑ j, u j * coefficients v 0 (S.f i g) j)) (ae_of_all _ fun g => by
      rw [← T_cmb]
      show cis (pinned _ g _) = cis (g.rep _)
      rw [pinned_mass _ _ (mass_dir _)])
  rw [enr_cmb hv] at h
  exact h

end IGBlueprint.Lib.N46_2Fin
