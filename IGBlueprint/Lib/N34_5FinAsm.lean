import IGBlueprint.Lib.Stm34_3
import IGBlueprint.Lib.Stm32_3
import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.Stm34_5
import IGBlueprint.Lib.N34_5FinAsmC
import IGBlueprint.Lib.N32_3FinAsm

/-!
# Node 34.5: the frozen statement from the steps

`Open32_3`, `Open34_3`, `Open34_4`: the frozen statements of the other open inputs (the other group has the same wording).
`exists_base`: the canonical sample at a list of points. `visit_pull`: the clauses of one mark pass to the space of a sample.
`n34_5_asm`: the frozen statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law full_of_realizes measurable_ctr ae_pull)
open IGBlueprint.Lib.N30_2FinA2 (recovers_pull restrict_pull)

/-- 32.3 -/
def Open32_3 : Prop := IGBlueprint.Lib.Stm.n32_3
/-- 34.3 -/
def Open34_3 : Prop := IGBlueprint.Lib.Stm.n34_3
/-- 34.4 -/
def Open34_4 : Prop := IGBlueprint.Lib.Stm.n34_4

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The canonical rays: functions of the field which agree with each sample. -/
def Canon (F : WPField (sd k).r → PlaneRay) (z : ℂ) (θ : ℝ) (S : PlaneField → Ray) : Prop :=
  ∀ᵐ h ∂plaw (sd k), ∀ j : ℤ, ((F (nf (sd k).r z (θ * (sd k).σ) h)).addIndex j).aligned (sd k)
    (moveField ⊤ z (θ * (sd k).σ) h) → S h = ((F (nf (sd k).r z (θ * (sd k).σ) h)).addIndex j).sequence

theorem smp_of (hk : flowing k) {z : ℂ} {θ : ℝ} {A : PlaneField → Ray}
    (hA : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id A) : Smp k z θ A := by
  have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z θ id A := ⟨fits_plane hk, id_law k, hA⟩
  rw [sd_r hk] at this
  exact this

/-- **The canonical sample at a list of points.** -/
theorem exists_base (h32 : Open32_3) (h3 : Open34_3) (h4 : Open34_4) (hk : flowing k) (hF : PlaneVersion (sd k) F) {q : ℕ → ℂ}
    {u : ℂ} (hq : Sites q u) : ∃ L R : ℕ → PlaneField → Ray, Base k u q L R ∧ (∀ i, Canon F (q i) (π / 2) (L i)) ∧
      ∀ i, Canon F (q i) (-π / 2) (R i) := by
  choose L hLm hL hLe using fun i => exists_sample (good hk) hF (q i) (π / 2)
  choose R hRm hR hRe using fun i => exists_sample (good hk) hF (q i) (-π / 2)
  have hP := isProb_plaw (good hk)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray), (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, hP, ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [sd_r hk] at this
    exact this
  have r3 := fun i => h32 k (plaw (sd k)) (q i) id (L i) (R i) hk hP (smp_of hk (hL i)) (smp_of hk (hR i))
  have r4 := fun (h : k ≤ 2) i => h3 k (plaw (sd k)) (q i) id (L i) (R i) hk.1 h hP (smp_of hk (hL i)) (smp_of hk (hR i))
  have r5 := fun (h : 2 < k) i => h4 k (plaw (sd k)) (q i) id (L i) (R i) h hk.2 hP (smp_of hk (hL i)) (smp_of hk (hR i))
  refine ⟨L, R, ⟨hk, hq, fun i => ⟨hLm i, smp_of hk (hL i)⟩, fun i => ⟨hRm i, smp_of hk (hR i)⟩, ?_, fun i => ?_,
    fun i => (r3 i).1, fun i => (r3 i).2.1, fun i => (r3 i).2.2.2.2⟩, hLe, hRe⟩
  · have a1 : ∀ᵐ h ∂plaw (sd k), k ≤ 2 → ∀ i, (ctr k h).singleDisk k (wls (L i h) (R i h)) (q i) := by
      by_cases h : k ≤ 2
      · exact (ae_all_iff.2 fun i => (r4 h i).1).mono fun _ h _ i => (h i).2
      · exact ae_of_all _ fun _ h' => absurd h' h
    have a2 : ∀ᵐ h ∂plaw (sd k), 2 < k → ∀ i s, (ctr k h).onDisks k (wls (L i h) (R i h)) (q i) s := by
      by_cases h : 2 < k
      · exact (ae_all_iff.2 fun i => (r5 h i).1).mono fun _ h _ i => (h i).2
      · exact ae_of_all _ fun _ h' => absurd h' h
    filter_upwards [worldStep hk hF (range q) (countable_range q),
      ae_all_iff.2 fun i => sample_ray hk hF (id_law k) (hL i), ae_all_iff.2 fun i => sample_ray hk hF (id_law k) (hR i),
      (N32_2Fin.n32_2 k hk).1.2 (plaw (sd k)) q id (fun h i => L i h) (fun h i => R i h) ⟨hq.dense, fam _ L hL, fam _ R hR⟩, a1, a2]
      with h W eL eR hc b1 b2
    choose J hJ using eL
    choose J' hJ' using eR
    exact ⟨⟨_, _, W, full_of_realizes W hq.dense rfl hJ hJ' hc, fun i => ⟨J i, hJ i⟩, fun i => ⟨J' i, hJ' i⟩⟩, b1, b2⟩
  · by_cases h : k ≤ 2
    · exact (r4 h i).2
    · exact (r5 (not_le.1 h) i).2

section Pull

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {u z : ℂ} {L₀ R₀ : PlaneField → Ray} {L R : Ω → Ray}
  {e : PlaneField → Inward}

/-- **The clauses of one mark for a sample.** -/
theorem visit_pull (hh : HasLawOn P h (plaw (sd k))) (hn : NullMeasurableSet {g | (ctr k g).through z < (ctr k g).through u} (plaw (sd k)))
    (eL : ∀ᵐ x ∂P, L₀ (h x) = L x) (eR : ∀ᵐ x ∂P, R₀ (h x) = R x)
    (H : atEarlierVisit (plaw (sd k)) k z u id L₀ R₀ e) : atEarlierVisit P k z u h L R (fun x => e (h x)) := by
  obtain ⟨H1, i, H2, H3⟩ := H
  set Q : Measure Ω := P.restrict {x | (ctr k (h x)).through z < (ctr k (h x)).through u} with hQ
  have hac : Q ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hm : AEMeasurable h Q := hh.1.mono_ac hac
  have hmap : Q.map h = (plaw (sd k)).restrict {g | (ctr k g).through z < (ctr k g).through u} :=
    restrict_pull hh.1 hh.2 hn (ae_of_all _ fun _ => Iff.rfl)
  have eL' := hac.ae_le eL
  have eR' := hac.ae_le eR
  have ed : ∀ᵐ x ∂Q, wallData L₀ R₀ (h x) = wallData L R x := by
    filter_upwards [eL', eR'] with x h1 h2
    unfold wallData; rw [h1, h2]
  have eH : ∀ᵐ x ∂Q, wallSection k L₀ id (h x) = wallSection k L h x := by
    filter_upwards [eL'] with x h1
    unfold wallSection; rw [h1]; rfl
  refine ⟨?_, fun x => i (h x), ?_, ?_⟩
  · have h1 := ae_of_ae_map hm (by rw [hmap]; exact H1)
    filter_upwards [h1, ed] with x h2 h3
    rw [← h3]; exact h2
  · refine recovers_pull hm hmap H2 (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [ed] with x h3
    show (_, _, _) = (_, _, _)
    rw [h3]; rfl
  · have h1 := N73_1Fin.given_pull hm (by rw [hmap]; exact H3)
    refine RMk.given_congr h1 ?_ ?_
    · filter_upwards [ed, eH] with x h3 h4
      show (_, (_, _, _), _, _) = (_, (_, _, _), _, _)
      rw [h3, h4]; rfl
    · filter_upwards [eH] with x h4
      show (_, _) = (_, _)
      rw [h4]; rfl

end Pull

/-- The points of the list, the dyadic points and the target in one list. -/
theorem exists_sites (z : ℕ → ℂ) (u : ℂ) : ∃ q : ℕ → ℂ, Sites q u ∧ ∀ i, ∃ m, q m = z i := by
  set S : Set ℂ := insert u (range z ∪ dyadicSeeds ⊤) with hS
  have hd : dyadicSeeds ⊤ ⊆ S := fun x hx => Or.inr (Or.inr hx)
  have hc : S.Countable := ((countable_range z).union N31_2Fin.dy_countable).insert u
  have hi : S.Infinite := by
    obtain ⟨q₀, hq₀, hr₀⟩ := N31_7Fin.exists_enum_inj
    refine Set.Infinite.mono hd ?_
    show (N31_2Fin.dy).Infinite
    rw [← hr₀]; exact infinite_range_of_injective hq₀
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := S)
  have hr : range (fun n => (e n : ℂ)) = S := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  have hmem : ∀ x ∈ S, ∃ m, (e m : ℂ) = x := fun x hx => by rw [← hr] at hx; exact hx
  refine ⟨fun n => e n, ⟨⟨?_, Subtype.val_injective.comp e.injective⟩, by rw [hr]; exact hd, hmem u (Or.inl rfl)⟩,
    fun i => hmem _ (Or.inr (Or.inl ⟨i, rfl⟩))⟩
  show Dense (range fun n => (e n : ℂ))
  rw [hr]; exact dense_dy.mono hd

/-- **The frozen statement of 34.5** from the other open inputs and the steps. -/
theorem n34_5_asm (h34 : Open34_2) (h32 : Open32_3) (h3 : Open34_3) (h4 : Open34_4) (s1 : ChainStep) (s2 : SameStep)
    (s3 : ClockStep) (s4 : TipStep) (s5 : MeasStep) (s6 : DiskStep) (s7 : ProjStep) (s8 : PinStep) (s9 : ReadStep)
    (s10 : EdgeStep) : IGBlueprint.Lib.Stm.n34_5 := by
  intro Ω _ k P z u h L R hk hp hl hr
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hl : ∀ i, ordinarySample P (.plane (sd k).r) k (z i) (π / 2) h (L i) := fun i => by rw [sd_r hk]; exact hl i
  have hr : ∀ i, ordinarySample P (.plane (sd k).r) k (z i) (-π / 2) h (R i) := fun i => by rw [sd_r hk]; exact hr i
  have hh : HasLawOn P h (plaw (sd k)) := (hl 0).2.1
  have main : ∀ v : ℂ, (∀ᵐ x ∂P, ∀ i, (ordinaryContour k (h x)).atMark (z i)) ∧ ordinaryProjection P k v h z L R := by
    intro v
    obtain ⟨q, hq, hqz⟩ := exists_sites z v
    obtain ⟨L₀, R₀, B, cL, cR⟩ := exists_base h32 h3 h4 hk hF hq
    obtain ⟨e, g, S⟩ := s5 k v q L₀ R₀ B (B.geo.mono fun _ hg => s1 _ _ _ _ _ _ hk hq hg)
    obtain ⟨m, G⟩ := facts s2 s3 s6 s7 s8 s9 s10 S
    obtain ⟨X, hX, hX1, hX2, hX3, hX4⟩ := canon h34 s2 s4 G
    choose n hn using hqz
    refine ⟨?_, fun x => e (h x), fun x => X (h x), ?_, ?_, ?_, ?_, fun i => ?_⟩
    · filter_upwards [ae_pull hh G.ok] with x o i
      show (ctr k (h x)).η ⁻¹' {z i} = _
      ext t
      rw [← hn i]
      exact o.hit (n i)
    · have hm : AEMeasurable (fun h => (X h, invertedField (ordinaryInversion k)
          (reduceField (ordinaryInversion k).r (moveField ⊤ v 0 h)))) (P.map h) := by rw [hh.2]; exact hX.1
      refine ⟨hm.comp_aemeasurable hh.1, ?_⟩
      have h1 := hX.2
      rw [← hh.2, AEMeasurable.map_map_of_aemeasurable hm hh.1] at h1
      exact h1
    · exact recovers_pull hh.1 hh.2 hX1 (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
    · exact recovers_pull hh.1 hh.2 hX2 (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
    · exact ae_pull hh hX3
    · have eL : ∀ᵐ x ∂P, L₀ (n i) (h x) = L i x :=
        (sample_eq hF (by have := cL (n i); rw [hn i] at this; exact this) hh (hl i).2.2).mono fun _ h => h.symm
      have eR : ∀ᵐ x ∂P, R₀ (n i) (h x) = R i x :=
        (sample_eq hF (by have := cR (n i); rw [hn i] at this; exact this) hh (hr i).2.2).mono fun _ h => h.symm
      have hnull := null_act B (n i)
      have h5 := hX4 (n i)
      unfold act tm at hnull
      rw [hn i] at hnull h5
      exact visit_pull hh hnull eL eR h5
  exact ⟨(main (u 0)).1, fun j => (main (u j)).2⟩

end IGBlueprint.Lib.N34_5Fin
