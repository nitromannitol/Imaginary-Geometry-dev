import IGBlueprint.Lib.N3_2IntermediateInteriorLaw
import IGBlueprint.Lib.N3_2ActualColumnUniversalLaw
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open QuantumZipper

/-- The first physical exit of a path that is an exact capacity
prefix of a global interior and unbounded trace must be the target
tip. Finite capacity would give an interior limit in the surviving
domain, whereas unbounded capacity gives the target inverse limit. -/
theorem terminal_contact_of_intermediate_prefix {S : ℝ} (hS : 0<S)
    {D : Set ℂ} {γ η : ℝ→ℂ} {c : ℝ→ℝ} {ψi : ℂ→ℂ} {tip : ℂ}
    (hγ : ContinuousOn γ (Icc 0 S))
    (hγD : ∀ s∈Ioo 0 S,γ s∈D) (hγEnd : γ S∉D)
    (hγTip0 : γ 0≠tip) (htip : tip∉D)
    (hη : Continuous η) (hηH : ∀ t,0<t→η t∈H)
    (hη∞ : ∀ R : ℝ,∃ t : ℝ,0<t ∧ R<‖η t‖)
    (hψ : ContinuousOn ψi H) (hψD : MapsTo ψi H D)
    (hψ∞ : Tendsto ψi (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝 tip))
    (hc : ContinuousOn c (Ico 0 S)) (hcm : StrictMonoOn c (Ico 0 S)) (hc0 : c 0=0)
    (hRead : ∀ s∈Ioo 0 S,γ s=ψi (η (c s))) :
    γ S=tip := by
  have hcpos (s : ℝ) (hs : s∈Ioo 0 S) : 0<c s := by
    rw [←hc0]
    exact hcm ⟨le_rfl,hS⟩ ⟨hs.1.le,hs.2⟩ hs.1
  have hunbounded : ∀ R : ℝ,∃ s∈Ioo 0 S,R<c s := by
    by_contra! hb
    obtain ⟨R,hR⟩ := hb
    let q (n : ℕ) := S-S/((n:ℝ)+2)
    have hq (n : ℕ) : q n∈Ioo 0 S := by
      dsimp [q]
      constructor
      · have he := (div_lt_iff₀ (show 0<(n:ℝ)+2 by positivity)).2 (by nlinarith [Nat.cast_nonneg (α:=ℝ) n] : S<S*((n:ℝ)+2))
        linarith
      · linarith [div_pos hS (show 0<(n:ℝ)+2 by positivity)]
    have hqt : Tendsto q atTop (𝓝 S) := by
      have h' := (tendsto_const_div_atTop_nhds_zero_nat S).comp (tendsto_add_atTop_nat 2)
      simpa [q,Nat.cast_add,sub_zero] using (tendsto_const_nhds (x:=S)).sub h'
    have hqhalf (n : ℕ) : S/2≤q n := by
      dsimp [q]
      have he : S/((n:ℝ)+2)≤S/2 := div_le_div_of_nonneg_left hS.le (by norm_num) (by positivity)
      linarith
    have hhalf : S/2∈Ioo 0 S := ⟨by linarith,by linarith⟩
    have hmem (n : ℕ) : c (q n)∈Icc (c (S/2)) R :=
      ⟨hcm.monotoneOn ⟨hhalf.1.le,hhalf.2⟩ ⟨(hq n).1.le,(hq n).2⟩ (hqhalf n),hR _ (hq n)⟩
    obtain ⟨u,hu,σ,hσ,huconv⟩ := isCompact_Icc.tendsto_subseq hmem
    have hup : 0<u := (hcpos _ hhalf).trans_le hu.1
    have hηu := hηH u hup
    have hηconv := hη.continuousAt.tendsto.comp huconv
    have hψconv := (hψ (η u) hηu).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hηconv,Eventually.of_forall fun n=>hηH _ (hcpos _ (hq (σ n)))⟩)
    have hγconv := (hγ S ⟨hS.le,le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hqt.comp hσ.tendsto_atTop,Eventually.of_forall fun n=>Ioo_subset_Icc_self (hq (σ n))⟩)
    have he : (fun n=>ψi (η (c (q (σ n)))))=(fun n=>γ (q (σ n))) := by
      funext n;exact (hRead _ (hq (σ n))).symm
    rw [he] at hψconv
    have hEnd := tendsto_nhds_unique hγconv hψconv
    exact hγEnd (hEnd ▸ hψD hηu)
  have hSurj (u : ℝ) (hu : 0<u) : ∃ s∈Ioo 0 S,c s=u := by
    obtain ⟨b,hb,hb'⟩ := hunbounded u
    have hbc : ContinuousOn c (Icc 0 b) := hc.mono fun t ht=>⟨ht.1,ht.2.trans_lt hb.2⟩
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc hb.1.le hbc ⟨by rw [hc0];exact hu.le,hb'.le⟩
    have hsp : 0<s := by
      rcases hs.1.eq_or_lt with e|e
      · rw [←e,hc0] at he;exact False.elim (hu.ne' he.symm)
      · exact e
    exact ⟨s,⟨hsp,hs.2.trans_lt hb.2⟩,he⟩
  choose u hup hu∞ using fun n : ℕ=>hη∞ n
  choose s hs hcs using fun n : ℕ=>hSurj (u n) (hup n)
  have hη∞' : Tendsto (fun n=>η (u n)) atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun n=>(hu∞ n).le) tendsto_natCast_atTop_atTop)
  have hlim := hψ∞.comp (tendsto_inf.2 ⟨hη∞',tendsto_principal.2 (Eventually.of_forall fun n=>hηH _ (hup n))⟩)
  have he : (fun n=>ψi (η (u n)))=fun n=>γ (s n) := by
    funext n;rw [←hcs n];exact (hRead _ (hs n)).symm
  rw [he] at hlim
  have hCompact := isCompact_Icc.image_of_continuousOn hγ
  have hHit : tip∈γ '' Icc 0 S := hCompact.isClosed.mem_of_tendsto hlim
    (Eventually.of_forall fun n=>mem_image_of_mem _ (Ioo_subset_Icc_self (hs n)))
  obtain ⟨t,ht,he⟩ := hHit
  have htp : 0<t := by
    rcases ht.1.eq_or_lt with he'|he'
    · rw [←he'] at he;exact False.elim (hγTip0 he)
    · exact he'
  rcases ht.2.eq_or_lt with he'|he'
  · simpa [he'] using he
  · exact False.elim (htip (he ▸ hγD t ⟨htp,he'⟩))

end IGBlueprint.Lib.N3_2
