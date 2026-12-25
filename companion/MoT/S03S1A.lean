import MoT.SrfGroup

/-!
# Item 1.1, charts and marks (text §3, "Which data are retained")

A chart is undone by its inverse; marks and fields are carried by charts functorially; so equality of
surfaces with admissible marks is an equivalence relation. Boundary points and images of marks are marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S03S1

variable {U V W : Window} {f g : ℂ → ℂ} {F : Filter ℂ}

/-- The inverse of a chart is a chart. -/
theorem confOnto_inv (h : ConfOnto f V U) : ConfOnto (Function.invFunOn f (points V)) U V := by
  refine ⟨fun y hy => ?_, h.2.symm ⟨h.2.surjOn.rightInvOn_invFunOn, h.2.injOn.leftInvOn_invFunOn⟩⟩
  obtain ⟨z, hz, rfl⟩ := h.2.surjOn hy
  exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn V.isOpen h.1 h.2.injOn
    hz).differentiableAt.differentiableWithinAt

theorem confOnto_comp (hf : ConfOnto f V U) (hg : ConfOnto g W V) : ConfOnto (f ∘ g) W U :=
  ⟨hf.1.comp hg.1 hg.2.mapsTo, hf.2.comp hg.2⟩

/-- A chart depends only on its values on the window. -/
theorem chg_congr (γ : ℝ) (hfg : EqOn f g (points V)) (h : Fld U) : chg γ V f h = chg γ V g h :=
  Lib.N21_2Fin.pullAdd_congr_window h hfg fun z hz => by
    simp only [corr, hfg.deriv V.isOpen hz]

theorem comap_congr (F : Filter ℂ) {s : Set ℂ} (h : EqOn f g s) :
    F.comap f ⊓ 𝓟 s = F.comap g ⊓ 𝓟 s := by
  have key : ∀ a b : ℂ → ℂ, EqOn a b s → F.comap a ⊓ 𝓟 s ≤ F.comap b ⊓ 𝓟 s := fun a b hab =>
    le_inf (tendsto_iff_comap.1 ((tendsto_comap.mono_left inf_le_left).congr'
      (mem_inf_of_right (mem_principal.2 hab)))) inf_le_right
  exact le_antisymm (key f g h) (key g f h.symm)

theorem comap_comp (F : Filter ℂ) {s t : Set ℂ} (h : MapsTo g t s) :
    (F.comap f ⊓ 𝓟 s).comap g ⊓ 𝓟 t = F.comap (f ∘ g) ⊓ 𝓟 t := by
  rw [comap_inf, comap_comap, comap_principal, inf_assoc, inf_principal,
    inter_eq_self_of_subset_right (show t ⊆ g ⁻¹' s from h)]

theorem IsMark.le (h : IsMark U F) : F ≤ 𝓟 (points U) := by
  rcases h with ⟨z, hz, rfl⟩ | ⟨N, hN, h1, -⟩
  · exact le_principal_iff.2 (U.isOpen.mem_nhds hz)
  · exact le_principal_iff.2 (mem_of_superset (hN.toHasBasis.mem_of_mem trivial) (h1 0).2.2)

/-- A chart carries admissible marks back to admissible marks. -/
theorem IsMark.pull (hf : ConfOnto f V U) (h : IsMark U F) : IsMark V (F.comap f ⊓ 𝓟 (points V)) := by
  have hc : ContinuousOn f (points V) := hf.1.continuousOn
  rcases h with ⟨z, hz, rfl⟩ | ⟨N, hN, h1, h2⟩
  · obtain ⟨w, hw, rfl⟩ := hf.2.surjOn hz
    refine .inl ⟨w, hw, ?_⟩
    have hi := confOnto_inv hf
    have hl := hf.2.injOn.leftInvOn_invFunOn
    refine le_antisymm ?_ (le_inf (hc.continuousAt (V.isOpen.mem_nhds hw)).tendsto.le_comap
      (le_principal_iff.2 (V.isOpen.mem_nhds hw)))
    have ht : Tendsto (Function.invFunOn f (points V)) (𝓝 (f w)) (𝓝 w) := by
      have := (hi.1.continuousOn.continuousAt (U.isOpen.mem_nhds hz)).tendsto
      rwa [hl hw] at this
    exact ((ht.comp tendsto_comap).mono_left inf_le_left).congr'
      (mem_inf_of_right (mem_principal.2 hl))
  · refine .inr ⟨fun n => f ⁻¹' N n ∩ points V,
      ⟨(hN.toHasBasis.comap f).inf_principal _, fun m n hmn =>
        inter_subset_inter_left _ (preimage_mono (hN.antitone hmn))⟩, fun n => ⟨?_, ?_, inter_subset_right⟩,
      fun K hK hKc => ?_⟩
    · show IsOpen (f ⁻¹' N n ∩ points V)
      rw [inter_comm]
      exact hc.isOpen_inter_preimage V.isOpen (h1 n).1
    · obtain ⟨y, hy⟩ := (h1 n).2.1
      obtain ⟨z, hz, rfl⟩ := hf.2.surjOn ((h1 n).2.2 hy)
      exact ⟨z, hy, hz⟩
    · obtain ⟨n, hn⟩ := h2 (f '' K) ((image_mono hK).trans hf.2.image_eq.subset)
        (hKc.image_of_continuousOn (hc.mono hK))
      exact ⟨n, disjoint_left.2 fun z hz hzK => disjoint_left.1 hn hz.1 (mem_image_of_mem f hzK)⟩

/-- The image of a filter on the window under a chart is its pull-back under the inverse chart. -/
theorem map_eq (hf : ConfOnto f V U) (hF : F ≤ 𝓟 (points V)) :
    F.map f = F.comap (Function.invFunOn f (points V)) ⊓ 𝓟 (points U) := by
  have hl := hf.2.injOn.leftInvOn_invFunOn
  have hr := hf.2.surjOn.rightInvOn_invFunOn
  refine le_antisymm (le_inf (tendsto_iff_comap.1 ?_) ?_) fun s hs => ?_
  · exact tendsto_map'_iff.2 (tendsto_id.congr' (hF (mem_principal.2 fun z hz => (hl hz).symm)))
  · exact le_principal_iff.2 (hF (mem_principal.2 hf.2.mapsTo))
  · refine mem_inf_principal.2 (mem_of_superset (preimage_mem_comap (mem_map.1 hs)) fun y hy hyU => ?_)
    have : f (Function.invFunOn f (points V) y) ∈ s := hy
    rwa [hr hyU] at this

/-- A chart carries admissible marks forward to admissible marks. -/
theorem IsMark.map (hf : ConfOnto f V U) (h : IsMark V F) : IsMark U (F.map f) := by
  rw [map_eq hf (IsMark.le h)]
  exact IsMark.pull (confOnto_inv hf) h

/-- Forward and back again: nothing is lost. -/
theorem comap_map (hf : ConfOnto f V U) (hF : F ≤ 𝓟 (points V)) :
    (F.map f).comap f ⊓ 𝓟 (points V) = F := by
  rw [map_eq hf hF, comap_comp F hf.2.mapsTo,
    comap_congr (f := Function.invFunOn f (points V) ∘ f) (g := id) F
      (fun z hz => hf.2.injOn.leftInvOn_invFunOn hz), comap_id, inf_eq_left.2 hF]

/-! ### Surfaces -/

variable {n : ℕ}

theorem pull_valid (γ : ℝ) {S : Srf n} (hS : S.Valid) (hf : ConfOnto f V S.dom) : (S.pull γ V f).Valid :=
  fun i => IsMark.pull hf (hS i)

theorem pull_pull (γ : ℝ) (S : Srf n) (hf : Conf f V S.dom) (hg : Conf g W V) :
    (S.pull γ V f).pull γ W g = S.pull γ W (f ∘ g) := by
  show Srf.mk W _ _ = Srf.mk W _ _
  rw [Srf.mk.injEq]
  exact ⟨rfl, heq_of_eq (chg_comp γ hf hg S.field), funext fun i => comap_comp (S.mark i) hg.maps⟩

theorem pull_congr (γ : ℝ) (S : Srf n) (h : EqOn f g (points V)) : S.pull γ V f = S.pull γ V g := by
  show Srf.mk V _ _ = Srf.mk V _ _
  rw [Srf.mk.injEq]
  exact ⟨rfl, heq_of_eq (chg_congr γ h S.field), funext fun i => comap_congr (S.mark i) h⟩

theorem pull_id (γ : ℝ) {S : Srf n} (hS : S.Valid) : S.pull γ S.dom id = S := by
  obtain ⟨U, h, m⟩ := S
  show Srf.mk U _ _ = Srf.mk U _ _
  rw [Srf.mk.injEq]
  refine ⟨rfl, heq_of_eq (chg_id γ h), funext fun i => ?_⟩
  show (m i).comap id ⊓ 𝓟 (points U) = m i
  rw [comap_id, inf_eq_left.2 (IsMark.le (hS i))]

/-- Equality of surfaces with admissible marks is an equivalence relation. -/
theorem sameSrf_equivalence (γ : ℝ) (n : ℕ) :
    Equivalence fun S T : {S : Srf n // S.Valid} => SameSrf γ S.1 T.1 where
  refl S := ⟨id, ⟨differentiableOn_id, bijOn_id _⟩, (pull_id γ S.2).symm⟩
  symm := by
    rintro ⟨S, hS⟩ ⟨T, hT⟩ ⟨ψ, hψ, h⟩
    refine ⟨_, confOnto_inv hψ, ?_⟩
    have h1 := pull_pull γ S hψ.conf (confOnto_inv hψ).conf
    rw [← h, pull_congr (f := ψ ∘ Function.invFunOn ψ (points T.dom)) (g := id) γ S
      (fun z hz => hψ.2.surjOn.rightInvOn_invFunOn hz), pull_id γ hS] at h1
    exact h1.symm
  trans := by
    rintro ⟨S, hS⟩ ⟨T, hT⟩ ⟨R, hR⟩ ⟨ψ, hψ, h⟩ ⟨φ, hφ, h'⟩
    refine ⟨ψ ∘ φ, confOnto_comp hψ hφ, ?_⟩
    have h1 := pull_pull γ S hψ.conf hφ.conf
    rw [← h] at h1
    exact h'.trans h1

/-- A boundary point of the window (in the closure, not inside) is an admissible mark. -/
theorem isMark_bdry {x : ℂ} (hx : x ∈ closure (points U)) (hn : x ∉ points U) :
    IsMark U (bdryMark U x) := by
  refine .inr ⟨fun n : ℕ => Metric.ball x (1 / ((n : ℝ) + 1)) ∩ points U,
    ⟨Metric.nhds_basis_ball_inv_nat_succ.inf_principal _, fun m n hmn =>
      inter_subset_inter_left _ (Metric.ball_subset_ball (Nat.one_div_le_one_div hmn))⟩,
    fun n => ⟨Metric.isOpen_ball.inter U.isOpen, ?_, inter_subset_right⟩, fun K hK hKc => ?_⟩
  · exact mem_closure_iff_nhds.1 hx _ (Metric.ball_mem_nhds x Nat.one_div_pos_of_nat)
  · obtain ⟨n, -, h⟩ := Metric.nhds_basis_ball_inv_nat_succ.mem_iff.1
      (hKc.isClosed.isOpen_compl.mem_nhds fun h => hn (hK h))
    exact ⟨n, disjoint_left.2 fun z hz => h hz.1⟩

end MoT.S03S1
