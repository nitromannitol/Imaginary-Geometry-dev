import IGBlueprint.Lib.N29_8GeoRun

/-!
# Node 29.8, part A: the clock of the run and the curve of the traversal

`Trip.exists_clock`: the adapted clock against the clock of the traversal. `Trip.curve`: the run is the
traversal as a curve. `Trip.secants`: the secant argument of the traversal.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Geo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Fin

/-- The compactified time. -/
def cp (u : ℝ) : ℝ := u / (1 + u)

theorem cp_mem {u : ℝ} (hu : 0 ≤ u) : cp u ∈ Ico (0 : ℝ) 1 :=
  ⟨by unfold cp; positivity, by unfold cp; rw [div_lt_one (by linarith)]; linarith⟩

theorem cp_pos {u : ℝ} (hu : 0 < u) : 0 < cp u := by unfold cp; positivity

theorem cp_lt {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : cp u < cp v := by
  unfold cp; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem cp_cont : ContinuousOn cp (Ici 0) :=
  continuousOn_id.div (continuousOn_const.add continuousOn_id) fun u hu => by
    have : (0 : ℝ) ≤ u := hu
    show (1 : ℝ) + u ≠ 0
    positivity

theorem cp_inv {u : ℝ} (hu : 0 ≤ u) : cp u / (1 - cp u) = u := by
  have : (1 : ℝ) + u ≠ 0 := by positivity
  unfold cp; field_simp; ring

theorem inv_cp {w : ℝ} (hw : w < 1) : cp (w / (1 - w)) = w := by
  have : (1 : ℝ) - w ≠ 0 := (sub_pos.2 hw).ne'
  unfold cp; field_simp; ring

variable {e : PlaneRay} {l : Lens} {b : Passage} {t₀ t₁ : ℝ} {χ : ℝ → ℝ} {ρ : ℝ → ℂ}

open Classical in
/-- The change of clock. -/
def phi (I : Set ℝ) (Z : ℝ → ℂ) (χ : ℝ → ℝ) (w : ℝ) : ℝ :=
  if w ≤ 0 then 0 else if 1 ≤ w then 1 else
    Function.invFunOn (fun u => lt (χ u)) (Ioo 0 1) (kp I Z (w / (1 - w)).toNNReal)

namespace Trip
variable (h : Trip e l b t₀ t₁ χ ρ) (hR : Run (timesIn l e) (posIn l e))
include h hR

theorem phi_spec {u : ℝ≥0} (hu : 0 < u) : phi (timesIn l e) (posIn l e) χ (cp u) ∈ Ioo (0 : ℝ) 1 ∧
    lt (χ (phi (timesIn l e) (posIn l e) χ (cp u))) = kp (timesIn l e) (posIn l e) u := by
  have hu' : (0 : ℝ) < u := hu
  have h1 : ∃ v ∈ Ioo (0 : ℝ) 1, (fun u => lt (χ u)) v = kp (timesIn l e) (posIn l e) u := h.ex_time (kp_mem hR hu)
  have h2 : phi (timesIn l e) (posIn l e) χ (cp u) =
      Function.invFunOn (fun u => lt (χ u)) (Ioo 0 1) (kp (timesIn l e) (posIn l e) u) := by
    unfold phi
    rw [ite_eq_right (not_le.2 (cp_pos hu')), ite_eq_right (not_le.2 (cp_mem hu'.le).2), cp_inv hu'.le, Real.toNNReal_coe]
  rw [h2]
  exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩

/-- **The change of clock.** -/
theorem exists_clock : ∃ Φ : ℝ → ℝ, Clock Φ ∧ (∀ u : ℝ≥0, 0 < u → Φ (cp u) ∈ Ioo (0 : ℝ) 1 ∧
    lt (χ (Φ (cp u))) = kp (timesIn l e) (posIn l e) u) ∧
    ∀ u : ℝ≥0, (runPath (timesIn l e) (posIn l e)).η u = ρ (Φ (cp u)) := by
  set I := timesIn l e with hI
  set Z := posIn l e with hZ
  set Φ := phi I Z χ with hΦ
  have hs : ∀ u : ℝ≥0, 0 < u → Φ (cp u) ∈ Ioo (0 : ℝ) 1 ∧ lt (χ (Φ (cp u))) = kp I Z u := fun u hu => h.phi_spec hR hu
  have z0 : Φ 0 = 0 := by rw [hΦ]; unfold phi; rw [ite_eq_left le_rfl]
  have z1 : Φ 1 = 1 := by
    rw [hΦ]; unfold phi; rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]
  have hr : ∀ w ∈ Ioo (0 : ℝ) 1, ∃ u : ℝ≥0, 0 < u ∧ cp u = w := fun w hw => by
    have h1 : 0 < w / (1 - w) := div_pos hw.1 (sub_pos.2 hw.2)
    exact ⟨(w / (1 - w)).toNNReal, Real.toNNReal_pos.2 h1, by rw [Real.coe_toNNReal _ h1.le, inv_cp hw.2]⟩
  have hin : ∀ w ∈ Ioo (0 : ℝ) 1, Φ w ∈ Ioo (0 : ℝ) 1 := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := hr w hw; exact (hs u hu).1
  have hmap : ∀ w ∈ (Icc (0 : ℝ) 1), Φ w ∈ (Icc (0 : ℝ) 1) := fun w hw => by
    rcases Icc_cases hw with rfl | rfl | hw'
    · rw [z0]; exact m0
    · rw [z1]; exact m1
    · exact Ioo_subset_Icc_self (hin w hw')
  have hmono : StrictMonoOn Φ (Icc (0 : ℝ) 1) := by
    intro v hv w hw hvw
    rcases hv.1.eq_or_lt with h0 | h0
    · rw [← h0, z0]
      rcases hw.2.eq_or_lt with h1 | h1
      · rw [h1, z1]; exact one_pos
      · exact (hin w ⟨h0 ▸ hvw, h1⟩).1
    · have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨h0, hvw.trans_le hw.2⟩
      rcases hw.2.eq_or_lt with h1 | h1
      · rw [h1, z1]; exact (hin v hv').2
      · obtain ⟨u, hu, rfl⟩ := hr v hv'
        obtain ⟨u', hu', rfl⟩ := hr w ⟨h0.trans hvw, h1⟩
        have huu : u < u' := by
          by_contra hn
          rcases (not_lt.1 hn).eq_or_lt with h2 | h2
          · rw [h2] at hvw; exact lt_irrefl _ hvw
          · exact lt_asymm hvw (cp_lt u'.2 (by exact_mod_cast h2))
        rw [← h.time_lt (hs u hu).1 (hs u' hu').1, (hs u hu).2, (hs u' hu').2]
        exact kp_mono hR hu hu' huu
  have hsurj : ∀ v ∈ (Icc (0 : ℝ) 1), ∃ w ∈ (Icc (0 : ℝ) 1), Φ w = v := by
    intro v hv
    rcases Icc_cases hv with rfl | rfl | hv'
    · exact ⟨0, m0, z0⟩
    · exact ⟨1, m1, z1⟩
    · have ht := h.time_mem hv'
      have hc := ck_pos hR ht
      have hc' : 0 < (ck I Z (lt (χ v))).toNNReal := Real.toNNReal_pos.2 hc
      refine ⟨cp (ck I Z (lt (χ v))).toNNReal, Ico_subset_Icc_self (cp_mem (NNReal.coe_nonneg _)), ?_⟩
      obtain ⟨h1, h2⟩ := hs _ hc'
      rw [kp_ck hR ht] at h2
      exact le_antisymm ((h.time_le h1 hv').1 h2.le) ((h.time_le hv' h1).1 h2.ge)
  refine ⟨Φ, ⟨hmono, ?_, z0, z1⟩, hs, fun u => ?_⟩
  · let g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun u => ⟨Φ u, hmap u u.2⟩
    have hg : StrictMono g := fun u v huv => hmono u.2 v.2 huv
    have hgs : Function.Surjective g := fun t => by
      obtain ⟨w, hw, h1⟩ := hsurj t t.2
      exact ⟨⟨w, hw⟩, Subtype.ext h1⟩
    have hgc : Continuous g := (hg.orderIsoOfSurjective g hgs).continuous
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hgc
  · rcases eq_or_lt_of_le (zero_le (a := u)) with hu | hu
    · rw [← hu, run_zero, NNReal.coe_zero, show cp 0 = 0 by simp [cp], z0, h.trav.start]
    · rw [run_eq hu, ← (hs u hu).2]; exact h.pos_eq (hs u hu).1

omit h in
/-- **The run is the traversal as a curve.** -/
theorem curve (h : Trip e l b t₀ t₁ χ (value ∘ (l.traversal b.packedLine).run)) :
    hcurve (runPath (timesIn l e) (posIn l e)) = l.traversal b.packedLine := by
  obtain ⟨Φ, hΦ, hs, hX⟩ := h.exists_clock hR
  set c := l.traversal b.packedLine with hc
  have hcont : ContinuousOn c.run (Icc (0 : ℝ) 1) := N1_2.continuousOn_run _
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1, pt (value (c.run u)) = c.run u := by
    intro u hu
    have h1 : c.run u ≠ pole := fun h2 => (h.trav.mem u hu).2 (by
      show value (c.run u) = 0
      rw [h2]; rfl)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
    rw [← hw]; rfl
  have hstart : c.run 0 = pt 0 := by
    have h1 : Tendsto c.run (𝓝[>] 0) (𝓝 (c.run 0)) := by
      refine (hcont 0 m0).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ))]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have h2 : Tendsto (value ∘ c.run) (𝓝[>] 0) (𝓝 0) := by
      rw [← h.trav.start]
      refine (h.trav.path 0 ⟨le_rfl, one_pos⟩).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ))]
      exact nhdsWithin_mono _ Ioo_subset_Ico_self
    refine tendsto_nhds_unique h1 (((OnePoint.continuous_coe.tendsto _).comp h2).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with u hu using hin u hu
  have hfin : c.run 1 = pole := by
    have h1 : Tendsto c.run (𝓝[<] 1) (𝓝 (c.run 1)) := by
      refine (hcont 1 m1).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one (α := ℝ))]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    refine tendsto_nhds_unique h1 ((N1_1.tendsto_pole_of_norm h.trav.far).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu using hin u hu
  have hrep : Curve.ofFun c.run = c := N1_2.ofFun_run (N4_3Rep.hasRep c)
  have hcomp : Curve.ofFun (c.run ∘ Φ) = Curve.ofFun c.run :=
    StrongMarkov.ofFun_comp' hcont (fun u hu => hΦ.maps hu) hΦ.cont hΦ.mono.monotoneOn hΦ.zero hΦ.one
  refine Eq.trans ?_ (hcomp.trans hrep)
  unfold hcurve
  refine N1_2.ofFun_congr fun w hw => ?_
  rcases Icc_cases hw with rfl | rfl | hw'
  · rw [ite_eq_left zero_lt_one, zero_div, Real.toNNReal_zero, run_zero, Function.comp_apply, hΦ.zero, hstart]
  · rw [ite_eq_right (lt_irrefl _), Function.comp_apply, hΦ.one, hfin]
  · have h1 : 0 < w / (1 - w) := div_pos hw'.1 (sub_pos.2 hw'.2)
    have h2 : cp ((w / (1 - w)).toNNReal : ℝ) = w := by rw [Real.coe_toNNReal _ h1.le, inv_cp hw'.2]
    rw [ite_eq_left hw'.2, hX, h2]
    exact hin _ (hΦ.maps' hw')

omit hR h in
/-- The secant argument of the traversal. -/
theorem secants (h : Trip e l b t₀ t₁ χ (value ∘ (l.traversal b.packedLine).run)) :
    liftedSecants (Ico 0 1) (value ∘ (l.traversal b.packedLine).run) (boundaryPassage 0 0 (l.traversal b.packedLine)).arg ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (boundaryPassage 0 0 (l.traversal b.packedLine)).arg 0 t =
        ((value ∘ (l.traversal b.packedLine).run) t - (value ∘ (l.traversal b.packedLine).run) 0).arg := by
  set ρ := value ∘ (l.traversal b.packedLine).run with hρ
  have h0 : ∀ u ∈ Ico (0 : ℝ) 1, ρ u = 0 → u = 0 := fun u hu h1 => by
    by_contra hne
    exact (h.trav.mem u ⟨lt_of_le_of_ne hu.1 (Ne.symm hne), hu.2⟩).2 h1
  have hρi : InjOn ρ (Ico 0 1) := by
    intro u hu v hv he
    rcases hu.1.eq_or_lt with h1 | h1
    · subst h1; rw [h.trav.start] at he; exact (h0 v hv he.symm).symm
    rcases hv.1.eq_or_lt with h' | h'
    · subst h'; rw [h.trav.start] at he; exact h0 u hu he
    have h2 := (h.trav.lift u ⟨h1, hu.2⟩).symm.trans ((congrArg l.liftMap he).trans (h.trav.lift v ⟨h', hv.2⟩))
    exact h.trav.mono.injOn (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv)
      (lt_strictMono.injOn (h.sub (h.chi_mem ⟨h1, hu.2⟩)) (h.sub (h.chi_mem ⟨h', hv.2⟩)) (h.line.inj h2))
  exact Classical.epsilon_spec (N27_4Fin.exists_secants h.trav.path hρi fun t ht => by
    rw [h.trav.start, sub_zero]
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, h.trav.start]; simp
    · exact mem_clH.1 (h.trav.mem t ⟨h1, ht.2⟩).1)

end Trip

end IGBlueprint.Lib.N29_8Geo
