import IGBlueprint.Lib.N49_1FinDefs
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N47_2FinRad
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N36_2FinTarAbs

/-!
# Node 49.1: the surviving domains of two targets

`Ur u r t` is the domain of the radial path to `u` at the time `t`, in the half-plane. If a curve projects to the radial paths to `u` and to
`v`, then each `Ur u r t` which contains `v` is `Ur v r' t'` for some `t'` (`other`). Each `Ur u r t` is a component of the complement of a
past of the curve (`isComp`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def image_dth injOn_dth)
open IGBlueprint.Lib.N36_2Fin (Past Sv Cell Prj exists_cell)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N33_1Fin (dh_mem diskToHalf_pt sub_star_ne sub_star_ne' hd_dh dh_hd one_sub_ne)

local notation "I" => unitInterval

/-- The domain of the radial path to `u` in the half-plane. -/
def Ur (u : ℂ) (r : Radial) (t : ℝ≥0) : Set Sph := diskToHalf u '' (pt '' r.dom t)

/-- The path to `u` in the half-plane up to the time `t`. -/
def Cr (u : ℂ) (r : Radial) (t : ℝ≥0) : Set Sph := diskToHalf u '' (pt '' r.trace t)

theorem past_clk {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked c q φ) {s : ℝ} (hs : s ∈ I) : Past c (φ s) = q '' Icc 0 s := by
  have h0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have z : φ 0 = 0 := by
    obtain ⟨s, hs, e⟩ := h.surj h0
    exact le_antisymm (e ▸ h.mono h0 hs hs.1) (h.maps h0).1
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.surj ⟨hx.1, hx.2.trans (h.maps hs).2⟩
    rcases le_total y s with h1 | h1
    · exact ⟨y, ⟨hy.1, h1⟩, (h.run y hy).symm⟩
    · exact ⟨s, ⟨hs.1, le_rfl⟩, by rw [← h.run s hs, le_antisymm (h.mono hs hy h1) hx.2]⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hyI : y ∈ I := ⟨hy.1, hy.2.trans hs.2⟩
    exact ⟨φ y, ⟨(h.maps hyI).1, h.mono hyI hs hy.2⟩, h.run y hyI⟩

variable {u v : ℂ} {r r' : Radial}

theorem pathF_image (r : Radial) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : pathF r '' Icc 0 s = pt '' r.trace (s/(1-s)).toNNReal := by
  have h1 : 0 < 1 - s := by linarith [hs.2]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h2 : 0 < 1 - x := by linarith [hx.2]
    refine ⟨_, ⟨(x/(1-x)).toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal ?_⟩, rfl⟩, ?_⟩
    · rw [div_le_div_iff₀ h2 h1]; nlinarith [hx.2]
    · unfold pathF; rw [ite_eq_left (show x < 1 by linarith)]
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have h3 : (t:ℝ) ≤ s/(1-s) := by
      have := ht.2; rwa [Real.le_toNNReal_iff_coe_le (div_nonneg hs.1 h1.le)] at this
    have h4 : (0:ℝ) < 1 + t := by positivity
    have h5 : (t:ℝ)/(1+t) < 1 := by rw [div_lt_one h4]; linarith
    refine ⟨t/(1+t), ⟨by positivity, ?_⟩, ?_⟩
    · rw [le_div_iff₀ h1] at h3
      rw [div_le_iff₀ h4]; nlinarith
    · unfold pathF; rw [ite_eq_left h5]
      have h6 : (t:ℝ)/(1+t)/(1 - t/(1+t)) = t := by field_simp; ring
      rw [h6, Real.toNNReal_coe]

theorem toHalf_zero : diskToHalf u (pt 0) = pt u := by
  rw [diskToHalf_pt zero_ne_one]; unfold N33_1Fin.dh; simp

/-- **The pasts of the path in the half-plane.** -/
theorem past_branch (h : Whole r) (hu : u ∈ H) :
    (∀ t, ∃ ρ ∈ I, Past (r.path.map (diskToHalf u)) ρ = Cr u r t) ∧
      ∀ ρ ∈ I, pt u ∉ Past (r.path.map (diskToHalf u)) ρ → ∃ t, Past (r.path.map (diskToHalf u)) ρ = Cr u r t := by
  have hT := N59_2Fin.continuous_diskToHalf u hu
  obtain ⟨φ, hφ⟩ := clocked_fun h.cont_path
  rw [← path_def] at hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Clocked (r.path.map (diskToHalf u)) (diskToHalf u ∘ r.path.run) ψ :=
    clocked_fun (hT.comp (N17_2Window.continuous_run _)).continuousOn
  have key : ∀ s ∈ I, Past (r.path.map (diskToHalf u)) (ψ (φ s)) = diskToHalf u '' (pathF r '' Icc 0 s) := fun s hs => by
    rw [past_clk hψ (hφ.maps hs), image_comp]
    exact congrArg _ (past_clk hφ hs)
  constructor
  · intro t
    have h4 : (0:ℝ) < 1 + t := by positivity
    have h5 : (t:ℝ)/(1+t) < 1 := by rw [div_lt_one h4]; linarith
    have h7 : (t:ℝ)/(1+t) ∈ I := ⟨by positivity, h5.le⟩
    refine ⟨_, hψ.maps (hφ.maps h7), ?_⟩
    have h6 : (t:ℝ)/(1+t)/(1 - t/(1+t)) = t := by field_simp; ring
    rw [key _ h7, pathF_image r ⟨h7.1, h5⟩, h6, Real.toNNReal_coe]; rfl
  · intro ρ hρ hn
    obtain ⟨x, hx, rfl⟩ := hψ.surj hρ
    obtain ⟨s, hs, rfl⟩ := hφ.surj hx
    rw [key s hs] at hn ⊢
    rcases hs.2.lt_or_eq with h1 | h1
    · exact ⟨_, by rw [pathF_image r ⟨hs.1, h1⟩]; rfl⟩
    · refine absurd ⟨pathF r 1, ⟨1, ⟨zero_le_one, h1.ge⟩, rfl⟩, ?_⟩ hn
      unfold pathF; rw [ite_eq_right (lt_irrefl _), toHalf_zero]

/-! ### The component of the target -/

theorem isEmb (hu : u ∈ H) : Topology.IsEmbedding (fun z : ℂ => diskToHalf u (pt z)) :=
  ((N59_2Fin.continuous_diskToHalf u hu).isClosedEmbedding (N36_2Fin.inj_toHalf hu)).isEmbedding.comp
    OnePoint.isOpenEmbedding_coe.isEmbedding

theorem comp_emb {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f) {S : Set X} {x : X}
    (hx : x ∈ S) : f '' connectedComponentIn S x = connectedComponentIn (f '' S) (f x) := by
  apply Subset.antisymm
  · exact (isPreconnected_connectedComponentIn.image f hf.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hx)) (image_mono (connectedComponentIn_subset _ _))
  · have h1 : connectedComponentIn (f '' S) (f x) ⊆ f '' S := connectedComponentIn_subset _ _
    obtain ⟨V, hV, he⟩ := subset_image_iff.1 h1
    rw [← he]
    refine image_mono ?_
    have h2 : IsPreconnected V := hf.isInducing.isPreconnected_image.1 (by rw [he]; exact isPreconnected_connectedComponentIn)
    refine h2.subset_connectedComponentIn ?_ hV
    have : f x ∈ f '' V := by rw [he]; exact mem_connectedComponentIn (mem_image_of_mem f hx)
    exact (hf.injective.mem_set_image).1 this

theorem toHalf_D (hu : u ∈ H) : (fun z : ℂ => diskToHalf u (pt z)) '' D = half := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, dh_mem hu hz, ?_⟩
    exact (diskToHalf_pt fun h => one_sub_ne hz (by rw [h, sub_self])).symm
  · rintro _ ⟨y, hy, rfl⟩
    have h0 : y - star u ≠ 0 := sub_star_ne' hu (subset_closure hy)
    have h1 : N33_1Fin.hd u y ∈ D := mem_ball_zero_iff.2 (N47_2Fin.norm_hd_lt hu hy)
    exact ⟨_, h1, (diskToHalf_pt fun h => one_sub_ne h1 (by rw [h, sub_self])).trans (by rw [dh_hd hu h0])⟩

theorem mem_chalf (hu : u ∈ H) : pt u ∈ closure half := subset_closure ⟨u, hu, rfl⟩

theorem isClosed_cr (h : Whole r) (hu : u ∈ H) (t : ℝ≥0) : IsClosed (Cr u r t) := by
  unfold Cr Radial.trace
  exact (((isCompact_Icc.image h.tip_cont).image OnePoint.continuous_coe).image (N59_2Fin.continuous_diskToHalf u hu)).isClosed

theorem zero_dom (h : Whole r) (t : ℝ≥0) : (0:ℂ) ∈ r.dom t := RadGen.zero_mem_radialDomain (RadSew.contW h.cont t)

/-- **The survivor of the path is its domain.** -/
theorem sv_cr (h : Whole r) (hu : u ∈ H) (t : ℝ≥0) : Cell (Cr u r t) (pt u) (Ur u r t) ∧ Sv (Cr u r t) (pt u) = Ur u r t ∧
    Ur u r t = connectedComponentIn (half \ Cr u r t) (pt u) := by
  have h1 : r.dom t = connectedComponentIn (D \ r.trace t) 0 := (h.gen t).2.2.2.2.2
  have h0 : (0:ℂ) ∈ D \ r.trace t := connectedComponentIn_subset _ _ (h1 ▸ zero_dom h t)
  have h2 : Ur u r t = connectedComponentIn (half \ Cr u r t) (pt u) := by
    have := comp_emb (isEmb hu) h0
    unfold Ur Cr
    rw [h1, image_image, this, image_sdiff (isEmb hu).injective, toHalf_D hu, image_image, toHalf_zero]
  have h3 : pt u ∉ Cr u r t := by
    unfold Cr; rw [image_image, ← toHalf_zero (u := u)]
    exact fun h' => h0.2 (((isEmb hu).injective.mem_set_image).1 h')
  have h4 := exists_cell (isClosed_cr h hu t) (mem_chalf hu) h3
  obtain ⟨N, h5, h6, h7⟩ := h4.near
  have h8 : Sv (Cr u r t) (pt u) = Ur u r t := by rw [h2]; exact h4.comp_eq (h7 ⟨h6, ⟨u, hu, rfl⟩⟩)
  exact ⟨h8 ▸ h4, h8, h2⟩

/-! ### The survivors of a curve -/

variable {A : Curve}

/-- **The survivors of a curve are the domains of its projection.** -/
theorem surv (h : Whole r) (hu : u ∈ H) (h0 : A.start = pt 0) (htr : A.trace = closure half)
    (hp : A.projectsTo half (pt u) (r.path.map (diskToHalf u))) :
    (∀ t, ∃ s ∈ I, pt u ∉ Past A s ∧ Sv (Past A s) (pt u) = Ur u r t) ∧
      ∀ s ∈ I, pt u ∉ Past A s → ∃ t, Sv (Past A s) (pt u) = Ur u r t := by
  have hu0 : pt u ≠ A.start := fun e => by
    have : u = 0 := OnePoint.coe_injective (e.trans h0)
    rw [this] at hu; exact lt_irrefl (0:ℝ) hu
  obtain ⟨Q, P⟩ := (N36_2Fin.projects_iff (htr ▸ mem_chalf hu) hu0).1 hp
  obtain ⟨b1, b2⟩ := past_branch h hu
  constructor
  · intro t
    obtain ⟨ρ, hρ, e⟩ := b1 t
    obtain ⟨s, hs, rfl⟩ := P.img.symm.subset hρ
    have h1 : Sv (Past A s) (pt u) = Ur u r t := by rw [P.sv s hs, e, (sv_cr h hu t).2.1]
    refine ⟨s, ⟨hs.1, hs.2.trans P.le⟩, fun h' => ?_, h1⟩
    rw [N36_2Fin.sv_empty h'] at h1
    exact (sv_cr h hu t).1.nonempty.ne_empty h1.symm
  · intro s hs hn
    have hs' : s ∈ Icc 0 (A.firstTime {pt u}) := ⟨hs.1, by
      by_contra h'
      exact hn ⟨_, ⟨P.pos.le, (not_le.1 h').le⟩, P.at_⟩⟩
    have h2 := P.sv s hs'
    have h3 : pt u ∉ Past (r.path.map (diskToHalf u)) (Q s) := fun h' => by
      rw [N36_2Fin.sv_empty h'] at h2
      exact (exists_cell (N36_2Fin.isClosed_past A s) (mem_chalf hu) hn).nonempty.ne_empty h2
    obtain ⟨t, ht⟩ := b2 _ (P.mapsQ hs') h3
    exact ⟨t, by rw [h2, ht, (sv_cr h hu t).2.1]⟩

/-- **The domain of `u` is a domain of each point in it.** -/
theorem other (h : Whole r) (hu : u ∈ H) (h' : Whole r') (hv : v ∈ H) (h0 : A.start = pt 0) (htr : A.trace = closure half)
    (hp : A.projectsTo half (pt u) (r.path.map (diskToHalf u))) (hq : A.projectsTo half (pt v) (r'.path.map (diskToHalf v)))
    {t : ℝ≥0} (hm : pt v ∈ Ur u r t) : ∃ t', Ur v r' t' = Ur u r t := by
  obtain ⟨s, hs, hn, e⟩ := (surv h hu h0 htr hp).1 t
  have hc := exists_cell (N36_2Fin.isClosed_past A s) (mem_chalf hu) hn
  rw [e] at hc
  have hv' : pt v ∉ Past A s := (hc.sub hm).2
  obtain ⟨t', ht'⟩ := (surv h' hv h0 htr hq).2 s hs hv'
  exact ⟨t', ht'.symm.trans (hc.eq_of (N36_2Fin.isClosed_past A s) (mem_chalf hv) hv' (subset_closure hm))⟩

/-- Each domain is a component of the complement of a past. -/
theorem isComp (h : Whole r) (hu : u ∈ H) (h0 : A.start = pt 0) (htr : A.trace = closure half)
    (hp : A.projectsTo half (pt u) (r.path.map (diskToHalf u))) (t : ℝ≥0) : ∃ s ∈ I, IsComp (A.remaining half s) (Ur u r t) := by
  obtain ⟨s, hs, hn, e⟩ := (surv h hu h0 htr hp).1 t
  have hc := exists_cell (N36_2Fin.isClosed_past A s) (mem_chalf hu) hn
  rw [e] at hc
  obtain ⟨z, h1, h2⟩ := hc.comp
  refine ⟨s, hs, ?_⟩
  have h3 : A.remaining half s = half \ Past A s := by
    unfold Curve.remaining; rw [N15_1.trace_part A le_rfl hs.1 hs.2]; rfl
  rw [h3]
  exact ⟨z, hc.sub h1, h2⟩

end IGBlueprint.Lib.N49_1Fin
