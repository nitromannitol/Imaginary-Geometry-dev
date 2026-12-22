import IGBlueprint.Lib.N27_5FinHRCut

/-!
# Node 27.5: the field near a fresh arc of a ray determines the heights of this arc

`heightRead`: the statement `HeightRead k` for every flow parameter. The relation is `Rd`. Its first clause is the
boundary value of the field at the tip of a stopped ray (`law_tip`), read along a passage (`reads_of_tip`). Its second
clause is `heights_of_reads`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (rb)
open IGBlueprint.Lib.N25_1Fin

/-- One ray sample is regular. -/
theorem ae_rg1 {b : Background} {p : Seed} (hp : p.good) (hb : b.fits p) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, N25_1Fin.Rg p (around b.U z) (γ x) := by
  obtain ⟨hz, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    exact rg_proper (exitLaws_of N22_1Fin.n22_1_of hp (N30_2Around.properData_around _ h1 hU h3 h2 hz)) hs'
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hfull := (entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) hp).full
    rw [← he.2] at hfull
    filter_upwards [hal, ae_of_ae_map he.1 hfull] with x ⟨j, _, hj⟩ hx
    rw [hj, around_top hU]
    exact rg_plane hx j

/-- **The passages of a ray have the relation with its field.** -/
theorem ae_rd {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (p : Seed)
    (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → Ray) (O : Window) (l : Sheet) (hS : OnSheet P k b p θ h γ O l) :
    ∀ᵐ x ∂P, ∀ (m : ℤ) (α β : ℝ), let a := Passage.fromRay b.U l.z (γ x) p θ m
      α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ points O → (∀ s ∈ Icc α β, l.marked b.U (γ x) s m) →
        Rd k O (l.field O p (h x)) a α β := by
  obtain ⟨hp, rfl, hb, -, hs, hO, hl⟩ := hS
  have hq : p.q < 4 := hk.2
  obtain ⟨W, hW⟩ := exists_wins hs.1
  have hob : ∀ j, ∃ O₁, N27_3K8.Ob b l.z (W j) O₁ := fun j => by
    obtain ⟨O₁, R, -, h1, -⟩ := N27_3K8.exists_windows (b := b) (z := fun _ => l.z) (V := fun _ => W j)
      (fun _ => hW.zero j) (fun _ => hW.conn j) (fun _ => hW.cpt j) fun _ => hW.sub j
    exact ⟨O₁, h1 0⟩
  choose O₁ hO₁ using hob
  have h1 : ∀ᵐ x ∂P, ∀ (j : ℕ) (q : ℚ) (d c : ℚ × ℚ × ℚ) (w : ℚ × ℚ),
      closure (ball (rc c - l.z) (c.2.2 : ℝ)) ⊆ points (W j) → (0 : ℂ) ∉ ball (rc c - l.z) (c.2.2 : ℝ) →
        TipRel p (W j) l.z q d (rc c - l.z) (c.2.2 : ℝ) (rp w - l.z) (N27_3K8.seen b p l.z θ (O₁ j) (h x))
          (Ray.stop (around b.U l.z) (W j) (γ x)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun q => ae_all_iff.2 fun d => ae_all_iff.2 fun c =>
      ae_all_iff.2 fun w => ?_
    by_cases h2 : closure (ball (rc c - l.z) (c.2.2 : ℝ)) ⊆ points (W j)
    · by_cases h3 : (0 : ℂ) ∉ ball (rc c - l.z) (c.2.2 : ℝ)
      · exact (ae_tipRel hp hq hb hs (hO₁ j) q (rp w - l.z) h2 h3).mono fun x hx _ _ => hx
      · exact ae_of_all _ fun x _ h4 => absurd h4 h3
    · exact ae_of_all _ fun x h4 => absurd h4 h2
  filter_upwards [h1, ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hq hb hs, ae_rg1 hp hb hs] with x x1 hF hg
  intro m α β a hαβ hI hpos hmk
  refine ⟨hpos, l.z, fun t _ => ray_ne, fun T q d c w hα hβ hE => ?_⟩
  obtain ⟨n, hn⟩ := hI ⟨hα.le, hβ.le⟩
  obtain ⟨j, j1, j2⟩ := exists_level_exit hF hg hW hO hn hE
  have hin : insideCompactly (W j) (around b.U l.z) := ⟨hW.cpt j, fun w hw => mem_around.2 (hW.sub j w hw)⟩
  have h0 : (0 : ℂ) ∉ ball (rc c - l.z) (c.2.2 : ℝ) := fun h2 => hE.start (by
    have := mem_rb.2 h2; rwa [zero_add] at this)
  have hR := tipVal_of_exit hF hg (hW.zero j) hin hn j2 hE (x1 j q d c w j1 h0)
  refine reads_of_tip hF hO hl hn hβ (hI ⟨hαβ.le, le_rfl⟩) (fun t ht => hmk t ⟨hα.le.trans ht.1.le, ht.2.le⟩) hE
    (subset_closure.trans (hO₁ j).inU.2) (fun y hy => ?_) hR
  have h2 : y - l.z ∈ ball (rc c - l.z) (c.2.2 : ℝ) := mem_rb.1 (by rwa [sub_add_cancel])
  have h3 := mem_around.1 ((hO₁ j).inO.2 (subset_closure (j1 (subset_closure h2))))
  rwa [sub_add_cancel] at h3

/-- **The field near a fresh arc of a ray determines the heights of this arc.** -/
theorem heightRead {k : ℝ} (hk : flowing k) : N27_5Fin.HeightRead k :=
  ⟨Rd k, fun P b p θ h γ O l _ hS => ae_rd hk P b p θ h γ O l hS,
    fun _ _ _ _ _ _ _ _ _ _ _ ha hb Ra Rb h1 h2 h3 h4 h5 hF fa fb =>
      heights_of_reads ha hb Ra Rb h1 h2 h3 h4 h5 hF fa fb⟩

end IGBlueprint.Lib.N27_5FinHR
