import IGBlueprint.Lib.N49_2FinCut
import IGBlueprint.Lib.N49_1FinDrv

/-!
# Node 49.2: a curve whose survivors are the domains of a radial path projects to this path

`branch_clock`: the clock of the radial path in the half-plane. `proj_of`: the converse of `N49_1Fin.surv`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N49_1Fin (Ur Cr past_clk pathF_image isEmb sv_cr toHalf_zero mem_chalf isClosed_cr)
open IGBlueprint.Lib.N36_2Fin (Past Sv sv_empty exists_cell isClosed_past Prj)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

variable {q : ℂ} {r : Radial}

/-- The radial path to `q` in the half-plane. -/
def tipH (q : ℂ) (r : Radial) (t : ℝ≥0) : Sph := diskToHalf q (pt (r.tip t))

theorem Ur_time (h : Whole r) (hq : q ∈ H) {t t' : ℝ≥0} (e : Ur q r t = Ur q r t') : t = t' := by
  unfold Ur at e
  rw [image_image, image_image] at e
  exact (N49_1Fin.dom_maps h.cont h.cont ((isEmb hq).injective.image_injective e)).1

theorem Ur_anti {t t' : ℝ≥0} (h : t ≤ t') : Ur q r t' ⊆ Ur q r t :=
  image_mono (image_mono (N20_2.radialDomain_anti h))

theorem off_cr (h : Whole r) (hq : q ∈ H) (t : ℝ≥0) : pt q ∉ Cr q r t := (sv_cr h hq t).1.off

theorem Ur_nonempty (h : Whole r) (hq : q ∈ H) (t : ℝ≥0) : (Ur q r t).Nonempty := (sv_cr h hq t).1.nonempty

/-- **The clock of the radial path in the half-plane.** -/
theorem branch_clock (h : Whole r) (hq : q ∈ H) : ∃ Φ : ℝ≥0 → ℝ, StrictMono Φ ∧ (∀ t, Φ t ∈ Ico (0:ℝ) 1) ∧
    (∀ t, (r.path.map (diskToHalf q)).run (Φ t) = tipH q r t) ∧ (∀ t, Past (r.path.map (diskToHalf q)) (Φ t) = Cr q r t) ∧
    (∀ ρ ∈ Ico (0:ℝ) 1, ∃ t, Φ t = ρ) ∧ (r.path.map (diskToHalf q)).run 1 = pt q := by
  set b := r.path.map (diskToHalf q) with hb
  have hT := N59_2Fin.continuous_diskToHalf q hq
  obtain ⟨φ, hφ⟩ := clocked_fun h.cont_path
  rw [← path_def] at hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Clocked b (diskToHalf q ∘ r.path.run) ψ := clocked_fun (hT.comp (N17_2Window.continuous_run _)).continuousOn
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have key : ∀ s ∈ I, Past b (ψ (φ s)) = diskToHalf q '' (pathF r '' Icc 0 s) := fun s hs => by
    rw [past_clk hψ (hφ.maps hs), image_comp]
    exact congrArg _ (past_clk hφ hs)
  have hrun : ∀ s ∈ I, b.run (ψ (φ s)) = diskToHalf q (pathF r s) := fun s hs =>
    (hψ.run _ (hφ.maps hs)).trans (congrArg _ (hφ.run s hs))
  have hone : ψ (φ 1) = 1 := by
    obtain ⟨x, hx, e⟩ := hψ.surj h1I
    obtain ⟨s, hs, rfl⟩ := hφ.surj hx
    have h2 : ψ (φ s) ≤ ψ (φ 1) := hψ.mono (hφ.maps hs) (hφ.maps h1I) (hφ.mono hs h1I hs.2)
    exact le_antisymm (hψ.maps (hφ.maps h1I)).2 (e.symm.le.trans h2)
  have h1 : b.run 1 = pt q := by
    rw [← hone, hrun 1 h1I]; unfold pathF; rw [ite_eq_right (lt_irrefl _), toHalf_zero]
  have cT : ∀ t : ℝ≥0, (t:ℝ)/(1+t) ∈ Ico (0:ℝ) 1 := fun t => by
    have h4 : (0:ℝ) < 1 + t := by positivity
    exact ⟨by positivity, by rw [div_lt_one h4]; linarith⟩
  have cT' : ∀ t : ℝ≥0, (t:ℝ)/(1+t)/(1 - t/(1+t)) = t := fun t => by
    have h4 : (0:ℝ) < 1 + t := by positivity
    field_simp; ring
  have cI : ∀ t : ℝ≥0, (t:ℝ)/(1+t) ∈ I := fun t => ⟨(cT t).1, (cT t).2.le⟩
  have hP : ∀ t : ℝ≥0, Past b (ψ (φ ((t:ℝ)/(1+t)))) = Cr q r t := fun t => by
    rw [key _ (cI t), pathF_image r (cT t), cT', Real.toNNReal_coe]; rfl
  have hm : Monotone fun t : ℝ≥0 => ψ (φ ((t:ℝ)/(1+t))) := fun t t' htt => by
    refine hψ.mono (hφ.maps (cI t)) (hφ.maps (cI t')) (hφ.mono (cI t) (cI t') ?_)
    have a1 : (0:ℝ) < 1 + t := by positivity
    have a2 : (0:ℝ) < 1 + t' := by positivity
    have a3 : (t:ℝ) ≤ t' := htt
    rw [div_le_div_iff₀ a1 a2]; nlinarith
  refine ⟨fun t => ψ (φ ((t:ℝ)/(1+t))), hm.strictMono_of_injective fun t t' e => ?_, fun t => ?_, fun t => ?_, hP, fun ρ hρ => ?_, h1⟩
  · have e1 : Cr q r t = Cr q r t' := by rw [← hP, ← hP]; exact congrArg _ e
    refine Ur_time h hq ?_
    rw [← (sv_cr h hq t).2.1, e1, (sv_cr h hq t').2.1]
  · have h2 := hψ.maps (hφ.maps (cI t))
    refine ⟨h2.1, lt_of_le_of_ne h2.2 fun e => off_cr h hq t ?_⟩
    rw [← hP]; exact ⟨1, ⟨zero_le_one, e.ge⟩, h1⟩
  · show b.run (ψ (φ ((t:ℝ)/(1+t)))) = _
    rw [hrun _ (cI t)]; unfold pathF; rw [ite_eq_left (cT t).2, cT', Real.toNNReal_coe]; rfl
  · obtain ⟨x, hx, e⟩ := hψ.surj ⟨hρ.1, hρ.2.le⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj hx
    have s1 : s < 1 := lt_of_le_of_ne hs.2 fun h' => by rw [h', hone] at e; exact hρ.2.ne e.symm
    have hp : 0 < 1 - s := by linarith
    refine ⟨(s/(1-s)).toNNReal, ?_⟩
    show ψ (φ _) = ρ
    rw [Real.coe_toNNReal _ (div_nonneg hs.1 hp.le), show s/(1-s)/(1+s/(1-s)) = s by field_simp; ring]
    exact e

/-- **The converse of `surv`.** -/
theorem proj_of (h : Whole r) (hq : q ∈ H) {G : Curve} (h0 : G.start = pt 0) (ht : G.trace = closure half)
    (S1 : ∀ s ∈ I, pt q ∉ Past G s → ∃ t, Sv (Past G s) (pt q) = Ur q r t)
    (S2 : ∀ t, ∃ s ∈ I, pt q ∉ Past G s ∧ Sv (Past G s) (pt q) = Ur q r t)
    (S3 : ∀ s ∈ I, ∀ t, pt q ∉ Past G s → Sv (Past G s) (pt q) = Ur q r t →
      (∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ < s → s < s₂ → pt q ∉ Past G s₂ → Sv (Past G s₁) (pt q) ≠ Sv (Past G s₂) (pt q)) → G.run s = tipH q r t) :
    G.projectsTo half (pt q) (r.path.map (diskToHalf q)) := by
  have hq0 : pt q ≠ G.start := fun e => by
    have : q = 0 := OnePoint.coe_injective (e.trans h0)
    rw [this] at hq; exact lt_irrefl (0:ℝ) hq
  have hx : pt q ∈ G.trace := ht ▸ mem_chalf hq
  obtain ⟨p1, p2, p3, p4⟩ := N36_2Fin.first_facts hx hq0
  rw [N36_2Fin.projects_iff hx hq0]
  set τ := G.firstTime {pt q}
  obtain ⟨Φ, Φm, ΦI, Φr, ΦP, Φs, b1⟩ := branch_clock h hq
  set b := r.path.map (diskToHalf q)
  have off : ∀ s, s < τ → pt q ∉ Past G s := by
    rintro s hs ⟨x, hx, e⟩; exact p4 x hx.1 (hx.2.trans_lt hs) e
  have onn : ∀ s, τ ≤ s → pt q ∈ Past G s := fun s hs => ⟨τ, ⟨p1.le, hs⟩, p3⟩
  have ex : ∀ s : ℝ, ∃ t, s ∈ Ico 0 τ → Sv (Past G s) (pt q) = Ur q r t := fun s => by
    by_cases hs : s ∈ Ico 0 τ
    · obtain ⟨t, ht⟩ := S1 s ⟨hs.1, hs.2.le.trans p2.2⟩ (off s hs.2); exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => absurd h' hs⟩
  choose θ hθ using ex
  set Q : ℝ → ℝ := fun s => if s < τ then Φ (θ s) else 1 with hQ
  have Q1 : ∀ s, s < τ → Q s = Φ (θ s) := fun s hs => ite_eq_left hs
  have Q2 : ∀ s, ¬ s < τ → Q s = 1 := fun s hs => ite_eq_right hs
  have sv1 : ∀ s ∈ Icc 0 τ, Sv (Past G s) (pt q) = Sv (Past b (Q s)) (pt q) := fun s hs => by
    by_cases h1 : s < τ
    · rw [Q1 s h1, ΦP, (sv_cr h hq _).2.1, hθ s ⟨hs.1, h1⟩]
    · have h2 : pt q ∈ Past b 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, b1⟩
      rw [Q2 s h1, sv_empty (onn s (not_lt.1 h1)), sv_empty h2]
  have ne : ∀ s, s ∈ Ico 0 τ → (Sv (Past G s) (pt q)).Nonempty := fun s hs => by rw [hθ s hs]; exact Ur_nonempty h hq _
  have inj : ∀ s ∈ Icc 0 τ, ∀ u ∈ Icc 0 τ, Q s = Q u ↔ Sv (Past G s) (pt q) = Sv (Past G u) (pt q) := fun s hs u hu => by
    refine ⟨fun e => by rw [sv1 s hs, sv1 u hu, e], fun e => ?_⟩
    by_cases h1 : s < τ
    · by_cases h2 : u < τ
      · rw [Q1 s h1, Q1 u h2]
        exact congrArg Φ (Ur_time h hq (by rw [← hθ s ⟨hs.1, h1⟩, ← hθ u ⟨hu.1, h2⟩, e]))
      · exact absurd (e.trans (sv_empty (onn u (not_lt.1 h2)))) (ne s ⟨hs.1, h1⟩).ne_empty
    · by_cases h2 : u < τ
      · exact absurd (e.symm.trans (sv_empty (onn s (not_lt.1 h1)))) (ne u ⟨hu.1, h2⟩).ne_empty
      · rw [Q2 s h1, Q2 u h2]
  have mono : MonotoneOn Q (Icc 0 τ) := fun s hs u hu hsu => by
    by_cases h2 : u < τ
    · have h1 : s < τ := hsu.trans_lt h2
      rw [Q1 s h1, Q1 u h2]
      refine Φm.monotone (not_lt.1 fun hlt => ?_)
      have h3 := N36_2Fin.sv_anti (isClosed_past G s) (isClosed_past G u) (N36_2Fin.past_mono G hsu) (mem_chalf hq)
      rw [hθ s ⟨hs.1, h1⟩, hθ u ⟨hu.1, h2⟩] at h3
      exact hlt.ne (Ur_time h hq (Subset.antisymm h3 (Ur_anti hlt.le)))
    · rw [Q2 u h2]
      by_cases h1 : s < τ
      · rw [Q1 s h1]; exact (ΦI _).2.le
      · rw [Q2 s h1]
  have maps : ∀ s ∈ Icc 0 τ, Q s ∈ I := fun s hs => by
    by_cases h1 : s < τ
    · rw [Q1 s h1]; exact ⟨(ΦI _).1, (ΦI _).2.le⟩
    · rw [Q2 s h1]; exact ⟨zero_le_one, le_rfl⟩
  have img : Q '' Icc 0 τ = I := by
    refine Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact maps s hs) fun ρ hρ => ?_
    rcases hρ.2.lt_or_eq with h1 | h1
    · obtain ⟨t, rfl⟩ := Φs ρ ⟨hρ.1, h1⟩
      obtain ⟨s, hs, h2, h3⟩ := S2 t
      have h4 : s < τ := not_le.1 fun h' => h2 (onn s h')
      refine ⟨s, ⟨hs.1, h4.le⟩, ?_⟩
      rw [Q1 s h4]
      exact congrArg Φ (Ur_time h hq ((hθ s ⟨hs.1, h4⟩).symm.trans h3))
    · exact ⟨τ, ⟨p1.le, le_rfl⟩, by rw [Q2 τ (lt_irrefl _), h1]⟩
  refine ⟨Q, p1, p2.2, p3, p4, b1, mono, ?_, img, sv1, fun s hs hf => ?_, inj⟩
  · have h1 : Monotone fun x : Icc 0 τ => (⟨Q x, maps x x.2⟩ : I) := fun x y hxy => mono x.2 y.2 hxy
    have h2 : Function.Surjective fun x : Icc 0 τ => (⟨Q x, maps x x.2⟩ : I) := fun ρ => by
      obtain ⟨s, hs, e⟩ := img.symm.subset ρ.2
      exact ⟨⟨s, hs⟩, Subtype.ext e⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (h1.continuous_of_surjective h2)
  · by_cases h1 : s < τ
    · rw [Q1 s h1, Φr]
      refine S3 s ⟨hs.1, hs.2.trans p2.2⟩ (θ s) (off s h1) (hθ s ⟨hs.1, h1⟩) fun s₁ i1 s₂ i2 l1 l2 h2 e => ?_
      have h3 : s₂ < τ := not_le.1 fun h' => h2 (onn s₂ h')
      exact hf s₁ ⟨i1.1, (l1.trans h1).le⟩ s₂ ⟨i2.1, h3.le⟩ l1 l2 ((inj s₁ ⟨i1.1, (l1.trans h1).le⟩ s₂ ⟨i2.1, h3.le⟩).2 e)
    · rw [Q2 s h1, b1, le_antisymm hs.2 (not_lt.1 h1), p3]

end IGBlueprint.Lib.N49_2Fin
