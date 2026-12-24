/-
Injective arcs inside a set of the sphere: splicing, the piece of a simple curve between two points of a connected part of it,
and the reversal.
-/
import IGBlueprint.Lib.N11_4TrimRegionFar

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

/-- `a` is joined to `b` in `S` by an injective arc, or `a = b`. -/
def Arc (S : Set Sph) (a b : Sph) : Prop :=
  a = b ∧ a ∈ S ∨ ∃ β : ℝ → Sph, ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧ β 0 = a ∧ β 1 = b ∧ MapsTo β (Icc 0 1) S

theorem Arc.mono {S T : Set Sph} {a b : Sph} (h : Arc S a b) (hST : S ⊆ T) : Arc T a b := by
  rcases h with ⟨e, ha⟩ | ⟨β, c, i, h0, h1, m⟩
  · exact Or.inl ⟨e, hST ha⟩
  · exact Or.inr ⟨β, c, i, h0, h1, m.mono_right hST⟩

theorem arc_flip : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) :=
  fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem Arc.symm {S : Set Sph} {a b : Sph} (h : Arc S a b) : Arc S b a := by
  rcases h with ⟨e, ha⟩ | ⟨β, c, i, h0, h1, m⟩
  · exact Or.inl ⟨e.symm, e ▸ ha⟩
  · refine Or.inr ⟨fun s => β (1 - s), c.comp (by fun_prop) arc_flip, fun s hs t ht h => ?_, ?_, ?_, m.comp arc_flip⟩
    · have := i (arc_flip hs) (arc_flip ht) h
      linarith
    · simpa using h1
    · simpa using h0

/-- An arc followed from the parameter `u` to the parameter `v`. -/
theorem arc_param {S : Set Sph} {β : ℝ → Sph} (c : ContinuousOn β (Icc 0 1)) (i : InjOn β (Icc 0 1)) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (m : MapsTo β (uIcc u v) S) : Arc S (β u) (β v) := by
  have mem : MapsTo (fun s : ℝ => u + (v - u) * s) (Icc 0 1) (uIcc u v) := by
    intro s hs
    rcases le_total u v with h | h
    · rw [uIcc_of_le h]
      constructor <;> nlinarith [hs.1, hs.2]
    · rw [uIcc_of_ge h]
      constructor <;> nlinarith [hs.1, hs.2]
  have sub : uIcc u v ⊆ Icc 0 1 := uIcc_subset_Icc hu hv
  by_cases e : u = v
  · subst e
    exact Or.inl ⟨rfl, m left_mem_uIcc⟩
  refine Or.inr ⟨fun s => β (u + (v - u) * s), c.comp (by fun_prop) (fun s hs => sub (mem hs)), fun s hs t ht h => ?_,
    by simp, ?_, m.comp mem⟩
  · have := i (sub (mem hs)) (sub (mem ht)) h
    exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm e)) (by linarith)
  · show β (u + (v - u) * 1) = β v
    rw [mul_one, add_sub_cancel]

theorem Arc.trans {S : Set Sph} {a b c : Sph} (h : Arc S a b) (h' : Arc S b c) : Arc S a c := by
  by_cases hac : a = c
  · refine Or.inl ⟨hac, ?_⟩
    rcases h with ⟨-, ha⟩ | ⟨β, -, -, h0, -, m⟩
    · exact ha
    · exact h0 ▸ m (left_mem_Icc.2 zero_le_one)
  rcases h with ⟨e, -⟩ | ⟨α, αc, αi, α0, α1, αm⟩
  · exact e ▸ h'
  rcases h' with ⟨e, hb⟩ | ⟨γ, γc, γi, γ0, γ1, γm⟩
  · exact e ▸ Or.inr ⟨α, αc, αi, α0, α1, αm⟩
  set T : Set ℝ := Icc 0 1 ∩ α ⁻¹' (γ '' Icc 0 1) with hT
  have Tc : IsClosed T := αc.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn γc).isClosed
  have T1 : (1 : ℝ) ∈ T :=
    ⟨right_mem_Icc.2 zero_le_one, 0, left_mem_Icc.2 zero_le_one, γ0.trans α1.symm⟩
  have Tb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  obtain ⟨ht0, s0, hs0, es⟩ := Tc.csInf_mem ⟨1, T1⟩ Tb
  set t0 := sInf T with ht0d
  have first : Arc S a (α t0) := by
    have h1 := arc_param (S := S) αc αi (left_mem_Icc.2 zero_le_one) ht0
      (αm.mono_left (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) ht0))
    rwa [α0] at h1
  have second : Arc S (α t0) c := by
    have h1 := arc_param (S := S) γc γi hs0 (right_mem_Icc.2 zero_le_one)
      (γm.mono_left (uIcc_subset_Icc hs0 (right_mem_Icc.2 zero_le_one)))
    rwa [es, γ1] at h1
  by_cases t00 : t0 = 0
  · have e : a = α t0 := by rw [t00, α0]
    exact e ▸ second
  by_cases s01 : s0 = 1
  · have e : α t0 = c := by rw [← es, s01, γ1]
    exact e ▸ first
  have pos : 0 < t0 := lt_of_le_of_ne ht0.1 (Ne.symm t00)
  have lt1 : 0 < 1 - s0 := sub_pos.2 (lt_of_le_of_ne hs0.2 s01)
  have mβ : MapsTo (fun u : ℝ => t0 * u) (Icc 0 1) (Icc 0 1) :=
    fun u hu => ⟨mul_nonneg ht0.1 hu.1, mul_le_one₀ ht0.2 hu.1 hu.2⟩
  have mδ : MapsTo (fun v : ℝ => s0 + (1 - s0) * v) (Icc 0 1) (Icc 0 1) :=
    fun v hv => ⟨by nlinarith [hs0.1, hv.1], by nlinarith [hs0.2, hv.2]⟩
  set β : ℝ → Sph := fun u => α (t0 * u) with hβ
  set δ : ℝ → Sph := fun v => γ (s0 + (1 - s0) * v) with hδ
  have βc : ContinuousOn β (Icc 0 1) := αc.comp (by fun_prop) mβ
  have δc : ContinuousOn δ (Icc 0 1) := γc.comp (by fun_prop) mδ
  have βi : InjOn β (Icc 0 1) := fun u hu v hv e =>
    mul_left_cancel₀ t00 (αi (mβ hu) (mβ hv) e)
  have δi : InjOn δ (Icc 0 1) := fun u hu v hv e => by
    have := γi (mδ hu) (mδ hv) e
    exact mul_left_cancel₀ lt1.ne' (by linarith)
  have β0 : β 0 = a := by simp only [hβ, mul_zero, α0]
  have β1 : β 1 = α t0 := by simp only [hβ, mul_one]
  have δ0 : δ 0 = α t0 := by simp only [hδ, mul_zero, add_zero, es]
  have δ1 : δ 1 = c := by simp only [hδ, mul_one, add_sub_cancel, γ1]
  have βm : MapsTo β (Icc 0 1) S := αm.comp mβ
  have δm : MapsTo δ (Icc 0 1) S := γm.comp mδ
  -- the first arc stops where it first meets the second
  have meet : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, β u = δ v → u = 1 := by
    intro u hu v hv e
    have m : t0 * u ∈ T := ⟨mβ hu, _, mδ hv, e.symm⟩
    have le : t0 ≤ t0 * u := csInf_le Tb m
    exact le_antisymm hu.2 (le_of_mul_le_mul_left (by rwa [mul_one]) pos)
  have join : β 1 = δ 0 := β1.trans δ0.symm
  set ρ : ℝ → Sph := fun s => if s ≤ 1 / 2 then β (2 * s) else δ (2 * s - 1) with hρ
  have m1 : MapsTo (fun s : ℝ => 2 * s) (Icc 0 (1 / 2)) (Icc 0 1) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have m2 : MapsTo (fun s : ℝ => 2 * s - 1) (Icc (1 / 2) 1) (Icc 0 1) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have eL : EqOn ρ (fun s => β (2 * s)) (Icc 0 (1 / 2)) := fun s hs => if_pos hs.2
  have eR : EqOn ρ (fun s => δ (2 * s - 1)) (Icc (1 / 2) 1) := by
    intro s hs
    rcases hs.1.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · show ρ s = δ (2 * s - 1)
      rw [hρ]
      dsimp only
      rw [if_pos h.ge, ← h]
      norm_num
      exact join
  have cont : ContinuousOn ρ (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (βc.comp (by fun_prop) m1).congr eL
    · exact (δc.comp (by fun_prop) m2).congr eR
  refine Or.inr ⟨ρ, cont, ?_, ?_, ?_, ?_⟩
  · have cross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → ¬ t ≤ 1 / 2 → ρ s ≠ ρ t := by
      intro s hs t ht h1 h2 e'
      have e : β (2 * s) = δ (2 * t - 1) :=
        (eL ⟨hs.1, h1⟩).symm.trans (e'.trans (eR ⟨(not_le.1 h2).le, ht.2⟩))
      have u1 := meet (2 * s) (m1 ⟨hs.1, h1⟩) (2 * t - 1) (m2 ⟨(not_le.1 h2).le, ht.2⟩) e
      have : δ 0 = δ (2 * t - 1) := by
        rw [← join]
        rwa [u1] at e
      have := δi (left_mem_Icc.2 zero_le_one) (m2 ⟨(not_le.1 h2).le, ht.2⟩) this
      exact h2 (by linarith)
    intro s hs t ht e
    by_cases h1 : s ≤ 1 / 2 <;> by_cases h2 : t ≤ 1 / 2
    · rw [eL ⟨hs.1, h1⟩, eL ⟨ht.1, h2⟩] at e
      have := βi (m1 ⟨hs.1, h1⟩) (m1 ⟨ht.1, h2⟩) e
      linarith
    · exact absurd e (cross s hs t ht h1 h2)
    · exact absurd e.symm (cross t ht s hs h2 h1)
    · rw [eR ⟨(not_le.1 h1).le, hs.2⟩, eR ⟨(not_le.1 h2).le, ht.2⟩] at e
      have := δi (m2 ⟨(not_le.1 h1).le, hs.2⟩) (m2 ⟨(not_le.1 h2).le, ht.2⟩) e
      linarith
  · rw [eL ⟨le_rfl, by norm_num⟩]
    show β (2 * 0) = a
    rw [mul_zero, β0]
  · rw [eR ⟨by norm_num, le_rfl⟩]
    show δ (2 * 1 - 1) = c
    norm_num [δ1]
  · intro s hs
    by_cases h : s ≤ 1 / 2
    · rw [eL ⟨hs.1, h⟩]
      exact βm (m1 ⟨hs.1, h⟩)
    · rw [eR ⟨(not_le.1 h).le, hs.2⟩]
      exact δm (m2 ⟨(not_le.1 h).le, hs.2⟩)

/-- A connected part of a simple curve holds the arc of the curve between any two of its points. -/
theorem arc_sub {β : ℝ → Sph} (c : ContinuousOn β (Icc 0 1)) (i : InjOn β (Icc 0 1)) {K : Set Sph}
    (hK : K ⊆ β '' Icc 0 1) (hc : IsPreconnected K) {a b : Sph} (ha : a ∈ K) (hb : b ∈ K) : Arc K a b := by
  set g : Icc (0 : ℝ) 1 → Sph := (Icc (0 : ℝ) 1).restrict β with hg
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have ge : IsClosedEmbedding g :=
    (continuousOn_iff_continuous_restrict.1 c).isClosedEmbedding (injOn_iff_injective.1 i)
  have img : g '' (g ⁻¹' K) = K := by
    refine image_preimage_eq_of_subset fun q hq => ?_
    obtain ⟨u, hu, e⟩ := hK hq
    exact ⟨⟨u, hu⟩, e⟩
  have pre : IsPreconnected (g ⁻¹' K) := by
    rw [← ge.isInducing.isPreconnected_image, img]
    exact hc
  have ord : OrdConnected (Subtype.val '' (g ⁻¹' K)) :=
    (pre.image _ continuous_subtype_val.continuousOn).ordConnected
  obtain ⟨u, hu, eu⟩ := hK ha
  obtain ⟨v, hv, ev⟩ := hK hb
  have mu : u ∈ Subtype.val '' (g ⁻¹' K) := ⟨⟨u, hu⟩, show β u ∈ K from eu ▸ ha, rfl⟩
  have mv : v ∈ Subtype.val '' (g ⁻¹' K) := ⟨⟨v, hv⟩, show β v ∈ K from ev ▸ hb, rfl⟩
  have m : MapsTo β (uIcc u v) K := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := ord.uIcc_subset mu mv hs
    exact hy
  have := arc_param (S := K) c i hu hv m
  rwa [eu, ev] at this

end IGBlueprint.Lib.N11_4
