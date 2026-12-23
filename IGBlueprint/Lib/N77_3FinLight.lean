import IGBlueprint.Lib.N77_3FinInner
import IGBlueprint.Lib.N4_5ZA
import IGBlueprint.Lib.N4_1BVCluster

/-!
# Node 77.3: factors of charts extend to the boundary

`light`: a connected set on which a chart is constant has one point. `exists_factor`: if the image of the chart `χ` is in
the image of the chart `ψ`, then `χ = ψ ∘ φ` for a chart `φ`, on the closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem Fine)
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half realPt_mem realPt_inj)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {φ ψ χ g : SphereMap}

/-- **A connected set on which a chart is constant has one point.** -/
theorem light (hψ : Sem ψ) (hp : ψ pole ∉ ψ '' half) {p : Sph} {C : Set Sph} (hC : IsPreconnected C)
    (h : ∀ y ∈ C, y ∈ closure half ∧ ψ y = p) : C.Subsingleton := by
  by_cases hin : ∃ c ∈ C, c ∈ half
  · obtain ⟨c, hc, hc'⟩ := hin
    have key : ∀ y ∈ C, y = c := fun y hy => by
      have hy' : y ∈ half := by
        by_contra hn
        exact sem_out hψ hp (h y hy).1 hn ⟨c, hc', by rw [(h y hy).2, (h c hc).2]⟩
      exact hψ.injh hy' hc' (by rw [(h y hy).2, (h c hc).2])
    exact fun a ha b hb => (key a ha).trans (key b hb).symm
  push Not at hin
  have hbd : ∀ y ∈ C, y = pole ∨ ∃ x, y = realPt x := fun y hy => by
    rcases closed_cases (h y hy).1 with h1 | h1 | h1
    · exact absurd h1 (hin y hy)
    · exact .inl h1
    · exact .inr h1
  -- a real point of the set is its only point
  have key : ∀ a : ℝ, realPt a ∈ C → ∀ y ∈ C, y = realPt a := by
    intro a ha y hy
    by_contra hne
    obtain ⟨δ, hδ, hδy⟩ : ∃ δ > 0, ∀ t ∈ Icc (a - δ) (a + δ), y ≠ realPt t := by
      rcases hbd y hy with h1 | ⟨b, h1⟩
      · exact ⟨1, one_pos, fun t _ e => OnePoint.coe_ne_infty _ (e.symm.trans h1)⟩
      · have hab : a ≠ b := fun e => hne (by rw [h1, e])
        refine ⟨|b - a| / 2, by have := abs_pos.2 (sub_ne_zero.2 hab.symm); linarith, fun t ht e => ?_⟩
        rw [h1] at e
        rw [← realPt_inj e] at ht
        have h2 : |b - a| ≤ |b - a| / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have := abs_pos.2 (sub_ne_zero.2 hab.symm)
        linarith
    have hex : ∀ {l r : ℝ}, l < r → ∃ t ∈ Ioo l r, realPt t ∉ C := fun {l r} hlr => by
      by_contra hn
      push Not at hn
      exact not_const hψ hlr p fun t ht => (h _ (hn t ht)).2
    obtain ⟨t₁, h1, h1'⟩ := hex (show a - δ < a by linarith)
    obtain ⟨t₂, h2, h2'⟩ := hex (show a < a + δ by linarith)
    set O₁ : Set Sph := pt '' {z : ℂ | t₁ < z.re ∧ z.re < t₂} with hO₁
    set O₂ : Set Sph := (realPt '' Icc t₁ t₂)ᶜ with hO₂
    have o1 : IsOpen O₁ := OnePoint.isOpenMap_coe _
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
    have o2 : IsOpen O₂ :=
      (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.isOpen_compl
    have hcov : C ⊆ O₁ ∪ O₂ := fun z hz => by
      by_cases hz' : z ∈ O₂
      · exact .inr hz'
      · obtain ⟨t, ht, rfl⟩ := not_not.1 hz'
        exact .inl ⟨(t : ℂ), ⟨lt_of_le_of_ne ht.1 fun e => h1' (e ▸ hz), lt_of_le_of_ne ht.2 fun e => h2' (e ▸ hz)⟩, rfl⟩
    obtain ⟨z, hz, hz1, hz2⟩ := hC O₁ O₂ o1 o2 hcov ⟨_, ha, (a : ℂ), ⟨h1.2, h2.1⟩, rfl⟩ ⟨y, hy, by
      rintro ⟨t, ht, e⟩
      exact hδy t ⟨by linarith [ht.1, h1.1], by linarith [ht.2, h2.2]⟩ e.symm⟩
    obtain ⟨w, hw, rfl⟩ := hz1
    rcases hbd _ hz with h3 | ⟨t, h3⟩
    · exact OnePoint.coe_ne_infty _ h3
    · rw [h3] at hz2
      have h4 : w = (t : ℂ) := OnePoint.coe_injective h3
      rw [h4] at hw
      exact hz2 ⟨t, ⟨le_of_lt hw.1, le_of_lt hw.2⟩, rfl⟩
  intro y hy z hz
  rcases hbd y hy with h1 | ⟨a, h1⟩
  · rcases hbd z hz with h2 | ⟨b, h2⟩
    · rw [h1, h2]
    · rw [h2] at hz ⊢; exact key b hz y hy
  · rw [h1] at hy ⊢; exact (key a hy z hz).symm

/-- Small connected neighborhoods in the half-plane. -/
theorem exists_nested {x : Sph} (hx : x ∈ closure half) : ∃ S : ℕ → Set Sph, Antitone S ∧ (∀ n, IsConnected (S n)) ∧
    (∀ n, S n ⊆ half) ∧ (∀ n, S n ∈ 𝓝[half] x) ∧ ∀ N ∈ 𝓝[half] x, ∃ n, S n ⊆ N := by
  have hne : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  by_cases hp : x = pole
  · subst hp
    refine ⟨fun n => half ∩ far n, fun m n hmn => ?_, fun n => ⟨?_, ?_⟩, fun n => inter_subset_left, fun n => ?_, ?_⟩
    · rintro p ⟨⟨z, hz, rfl⟩, h1⟩
      exact ⟨⟨z, hz, rfl⟩, pt_far.2 (lt_of_le_of_lt (by exact_mod_cast hmn) (pt_far.1 h1))⟩
    · exact hne.nonempty_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds ((far_open _).mem_nhds (pole_far _))))
    · have : half ∩ far (n : ℝ) = pt '' {z : ℂ | 0 < z.im ∧ (n : ℝ) < ‖z‖} := by
        ext p
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, h7⟩; exact ⟨z, ⟨hz, pt_far.1 h7⟩, rfl⟩
        · rintro ⟨z, ⟨hz, h7⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, pt_far.2 h7⟩
      show IsPreconnected (half ∩ far (n : ℝ))
      rw [this]
      exact (N4_5ZA.isPreconnected_out _).image _ OnePoint.continuous_coe.continuousOn
    · exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds ((far_open _).mem_nhds (pole_far _)))
    · intro N hN
      obtain ⟨O, hO, hpO, hON⟩ := mem_nhdsWithin.1 hN
      obtain ⟨ρ, -, h1⟩ := far_small hO hpO
      obtain ⟨n, hn⟩ := exists_nat_ge ρ
      refine ⟨n, ?_⟩
      rintro p ⟨⟨z, hz, rfl⟩, h2⟩
      exact hON ⟨h1 (pt_far.2 (hn.trans_lt (pt_far.1 h2))), ⟨z, hz, rfl⟩⟩
  · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
    have hmem : ∀ n : ℕ, pt '' (ball w (1 / ((n : ℝ) + 1)) ∩ H) ∈ 𝓝[half] (pt w) := fun n => by
      refine mem_nhdsWithin.2 ⟨pt '' ball w (1 / ((n : ℝ) + 1)), OnePoint.isOpenMap_coe _ isOpen_ball,
        ⟨w, mem_ball_self (by positivity), rfl⟩, ?_⟩
      rintro _ ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, ⟨hz, mem_half.1 h2⟩, rfl⟩
    refine ⟨fun n => pt '' (ball w (1 / ((n : ℝ) + 1)) ∩ H), fun m n hmn => ?_, fun n => ⟨?_, half_ball_conn _ _⟩,
      fun n => ?_, hmem, ?_⟩
    · exact image_mono (inter_subset_inter_left _ (ball_subset_ball (one_div_le_one_div_of_le (by positivity)
        (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
            linarith))))
    · exact hne.nonempty_of_mem (hmem n)
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩; exact mem_half.2 hz
    · intro N hN
      obtain ⟨O, hO, hpO, hON⟩ := mem_nhdsWithin.1 hN
      obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (hO.preimage OnePoint.continuous_coe) w hpO
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, ?_⟩
      rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact hON ⟨h1 (ball_subset_ball hn.le hz), mem_half.2 hz'⟩

/-- **The limits at the boundary.** -/
theorem exists_lim (hψ : Sem ψ) (hp : ψ pole ∉ ψ '' half) (hχ : ContinuousOn χ (closure half))
    (hg : ContinuousOn g half) (hgm : MapsTo g half half) (e : ∀ z ∈ half, ψ (g z) = χ z) {x : Sph}
    (hx : x ∈ closure half) : ∃ y, Tendsto g (𝓝[half] x) (𝓝 y) := by
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := exists_nested hx
  set K : ℕ → Set Sph := fun n => closure (g '' S n) with hK
  have hKh : ∀ n, K n ⊆ closure half := fun n => closure_mono ((image_mono (s3 n)).trans hgm.image_subset)
  have hKa : Antitone K := fun m n hmn => closure_mono (image_mono (s1 hmn))
  have hconn : IsConnected (⋂ n, K n) := N4_1BVCluster.connected_nested_inter (fun n => isClosed_closure) hKa
    fun n => ((s2 n).image g (hg.mono (s3 n))).closure
  have hval : ∀ y ∈ ⋂ n, K n, y ∈ closure half ∧ ψ y = χ x := by
    intro y hy
    have hyh : y ∈ closure half := hKh 0 (mem_iInter.1 hy 0)
    refine ⟨hyh, ?_⟩
    by_contra hne
    obtain ⟨O₁, O₂, o1, o2, h1, h2, h3⟩ := t2_separation hne
    have h4 : χ ⁻¹' O₂ ∈ 𝓝[half] x := (hχ x hx).mono_left (nhdsWithin_mono x subset_closure) (o2.mem_nhds h2)
    obtain ⟨n, hn⟩ := s5 _ h4
    obtain ⟨O, hO, hyO, hO'⟩ := mem_nhdsWithin.1 (hψ.cont y hyh (o1.mem_nhds h1))
    obtain ⟨_, h5, ⟨z, hz, rfl⟩⟩ := mem_closure_iff.1 (mem_iInter.1 hy n) O hO hyO
    have h6 : ψ (g z) ∈ O₁ := hO' ⟨h5, subset_closure (hgm (s3 n hz))⟩
    rw [e z (s3 n hz)] at h6
    exact disjoint_left.1 h3 h6 (hn hz)
  have hsub := light hψ hp hconn.2 hval
  obtain ⟨y, hy⟩ := hconn.1
  refine ⟨y, fun O hO => ?_⟩
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (V := K) (hKa.directed_ge) (fun n => isClosed_closure.isCompact)
    (fun n => isClosed_closure) (U := O) (mem_nhdsSet_iff_forall.2 fun z hz => by rw [hsub hz hy]; exact hO)
  exact Filter.mem_map.2 <| Filter.mem_of_superset (s4 n) fun z hz => hn (subset_closure (mem_image_of_mem g hz))

/-- **A factor of a chart is a chart.** -/
theorem exists_factor (hψ : Sem ψ) (hp : ψ pole ∉ ψ '' half) (hχ : Sem χ) (hs : χ '' half ⊆ ψ '' half) :
    ∃ φ, Sem φ ∧ ∀ z ∈ closure half, ψ (φ z) = χ z := by
  have hU : pole ∉ ψ '' half := by
    rintro ⟨q, hq, e⟩
    exact N17_2Comp.pole_not_mem_half (e ▸ hψ.up hq)
  have hc := N13_1Fin.cc_conformal hU (sem_cht hψ)
  have hi := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hc
  set G : ℂ → ℂ := fun z => Function.invFunOn (localCoord ψ) H (localCoord χ z) with hG
  have hm : ∀ z ∈ H, localCoord χ z ∈ {w : ℂ | pt w ∈ ψ '' half} := fun z hz => by
    show pt (localCoord χ z) ∈ ψ '' half
    rw [← hχ.pt_eq hz]; exact hs ⟨_, mem_half.2 hz, rfl⟩
  have hGd : DifferentiableOn ℂ G H := hi.1.comp hχ.diff hm
  have hGm : ∀ z ∈ H, G z ∈ H ∧ localCoord ψ (G z) = localCoord χ z := fun z hz => by
    have h1 : localCoord χ z ∈ localCoord ψ '' H := hc.2.surjOn (hm z hz)
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  set g : SphereMap := fun p => pt (G (value p)) with hg
  have gm : MapsTo g half half := by
    rintro _ ⟨z, hz, rfl⟩; exact mem_half.2 (hGm z hz).1
  have ge : ∀ z ∈ half, ψ (g z) = χ z := by
    rintro _ ⟨z, hz, rfl⟩
    show ψ (pt (G z)) = _
    rw [hψ.pt_eq (hGm z hz).1, (hGm z hz).2, ← hχ.pt_eq hz]
  have gc : ContinuousOn g half := by
    refine OnePoint.continuous_coe.comp_continuousOn (hGd.continuousOn.comp ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt
    · rintro _ ⟨z, hz, rfl⟩; exact hz
  have hlim : ∀ x ∈ closure half, ∃ y, Tendsto g (𝓝[half] x) (𝓝 y) := fun x hx => exists_lim hψ hp hχ.cont gc gm ge hx
  set φ : SphereMap := extendFrom half g with hφ
  have fc : ContinuousOn φ (closure half) := continuousOn_extendFrom subset_rfl hlim
  have fe : EqOn φ g half := fun z hz => extendFrom_eq (subset_closure hz) (gc z hz)
  have fval : ∀ z ∈ closure half, ψ (φ z) = χ z := by
    intro z hz
    have : (𝓝[half] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    have hφz : φ z ∈ closure half := by
      have h1 : MapsTo φ half half := fun z hz => by rw [fe hz]; exact gm hz
      exact closure_mono h1.image_subset (fc.image_closure ⟨z, hz, rfl⟩)
    have h1 : Tendsto (fun x => ψ (φ x)) (𝓝[half] z) (𝓝 (ψ (φ z))) := by
      refine (hψ.cont _ hφz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(fc z hz).mono_left (nhdsWithin_mono z subset_closure), ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [fe hx]; exact subset_closure (gm hx)
    have h2 : Tendsto (fun x => ψ (φ x)) (𝓝[half] z) (𝓝 (χ z)) := by
      refine ((hχ.cont z hz).mono_left (nhdsWithin_mono z subset_closure)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [fe hx, ge x hx]
    exact tendsto_nhds_unique h1 h2
  refine ⟨φ, ⟨fc, fun x hx y hy h1 => hχ.injh hx hy ?_, fun z hz => by rw [fe hz]; exact gm hz, ?_⟩, fval⟩
  · rw [← fval x (subset_closure hx), ← fval y (subset_closure hy), h1]
  · refine hGd.congr fun z hz => ?_
    show value (φ (pt z)) = _
    rw [fe (mem_half.2 hz)]; rfl

end IGBlueprint.Lib.N77_3Fin.Sup
