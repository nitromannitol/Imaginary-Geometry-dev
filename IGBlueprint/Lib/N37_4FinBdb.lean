import IGBlueprint.Lib.N37_4FinBda
import QuantumZipper.Proofs.Complex.RMTStep3
import LQGMetric.Complex.JordanMapCurve

/-!
# Node 37.4: charts along an open boundary arc

`Fam`: a simply connected domain with a family of charts, which read more and more of one open boundary arc from the upper half plane.
`Fam.exists_bdry`: the Riemann map to the disc has boundary values along the arc. `Fam.exists_map`: there is one chart for the whole arc.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H)

namespace IGBlueprint.Lib.N37_4Fin.Bd

/-- A family of charts along an open boundary arc with parameters `P`. -/
structure Fam (S : Set ℂ) (P : Set ℝ) {ι : Type} (A : ι → Set ℝ) (c : ι → ℂ → ℂ) (Y : ι → ℝ → ℝ) : Prop where
  op : IsOpen S
  pc : IsPreconnected S
  ne : S.Nonempty
  univ : S ≠ univ
  sq : QuantumZipper.CA.RMT.HasHoloSqrt S
  Po : IsOpen P
  Pc : OrdConnected P
  P0 : 0 ∈ P
  Ao : ∀ i, IsOpen (A i)
  AP : ∀ i, A i ⊆ P
  dir : ∀ p ∈ P, ∀ q ∈ P, ∃ i, p ∈ A i ∧ q ∈ A i
  Ym : ∀ i, StrictMonoOn (Y i) (A i)
  Yc : ∀ i, ContinuousOn (Y i) (A i)
  reg : ∀ i, ∀ p ∈ A i, ∃ r > 0, DifferentiableOn ℂ (c i) (H ∩ ball (Y i p : ℂ) r) ∧ MapsTo (c i) (H ∩ ball (Y i p : ℂ) r) S
  inj : ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, ∃ r > 0, ∀ z ∈ H ∩ ball (Y i p : ℂ) r, ∀ w ∈ H ∩ ball (Y i q : ℂ) r, c i z = c i w → z = w
  out : ∀ i, ∀ p ∈ A i, ∀ K ⊆ S, IsCompact K → ∀ᶠ z in 𝓝[H] (Y i p : ℂ), c i z ∉ K
  con : ∀ i j, ∀ p ∈ A i ∩ A j, p ≠ 0 → ∃ (l : Filter ℂ) (h h' : ℂ → ℂ), l.NeBot ∧ Tendsto h l (𝓝[H] (Y i p : ℂ)) ∧
    Tendsto h' l (𝓝[H] (Y j p : ℂ)) ∧ ∀ᶠ x in l, c i (h x) = c j (h' x)

theorem nhds_map {f : ℝ → ℝ} {A : Set ℝ} (hA : IsOpen A) (hm : StrictMonoOn f A) (hc : ContinuousOn f A) {p : ℝ} (hp : p ∈ A) :
    map f (𝓝 p) = 𝓝 (f p) := by
  refine le_antisymm (hc.continuousAt (hA.mem_nhds hp)) fun S hS => ?_
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (inter_mem (mem_map.1 hS) (hA.mem_nhds hp))
  have h2 : ∀ x ∈ Icc (p - ε / 2) (p + ε / 2), x ∈ f ⁻¹' S ∩ A := fun x hx => h1 (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have ha : p - ε / 2 ∈ Icc (p - ε / 2) (p + ε / 2) := ⟨le_rfl, by linarith⟩
  have hb : p + ε / 2 ∈ Icc (p - ε / 2) (p + ε / 2) := ⟨by linarith, le_rfl⟩
  refine mem_of_superset (Icc_mem_nhds (hm (h2 _ ha).2 hp (by linarith)) (hm hp (h2 _ hb).2 (by linarith))) ?_
  refine (intermediate_value_Icc (by linarith) (hc.mono fun x hx => (h2 x hx).2)).trans ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (h2 x hx).1

theorem neBot_D {ζ : ℂ} (h : ‖ζ‖ = 1) : (𝓝[ball (0 : ℂ) 1] ζ).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 h.le)

theorem eq_of_D {ζ ζ' : ℂ} (h : ‖ζ‖ = 1) (he : 𝓝[ball (0 : ℂ) 1] ζ = 𝓝[ball (0 : ℂ) 1] ζ') : ζ = ζ' := by
  have := neBot_D h
  exact tendsto_nhds_unique (f := id) (l := 𝓝[ball (0 : ℂ) 1] ζ) nhdsWithin_le_nhds (he ▸ nhdsWithin_le_nhds)

theorem neBot_H (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]; simp

namespace Fam
variable {S : Set ℂ} {P : Set ℝ} {ι : Type} {A : ι → Set ℝ} {c : ι → ℂ → ℂ} {Y : ι → ℝ → ℝ} (F : Fam S P A c Y)
  {κ G : ℂ → ℂ} (hκ : BijOn κ S (ball 0 1)) (hκd : DifferentiableOn ℂ κ S) (hG : BijOn G (ball 0 1) S)
  (hGd : DifferentiableOn ℂ G (ball 0 1)) (hl : LeftInvOn G κ S) {i : ι} {p : ℝ}
include F

theorem ev_mem (hp : p ∈ A i) : ∀ᶠ z in 𝓝[H] (Y i p : ℂ), c i z ∈ S := by
  obtain ⟨r, hr, -, h⟩ := F.reg i p hp
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)] with z h1 h2 using h ⟨h1, h2⟩

include hκ hG hGd hl in
theorem norm_lim (hp : p ∈ A i) : Tendsto (fun z => ‖κ (c i z)‖) (𝓝[H] (Y i p : ℂ)) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h0 : max a 0 < 1 := max_lt ha one_pos
    have hB : closedBall (0 : ℂ) (max a 0) ⊆ ball 0 1 := closedBall_subset_ball h0
    filter_upwards [F.out i p hp (G '' closedBall 0 (max a 0)) (by rintro _ ⟨w, hw, rfl⟩; exact hG.mapsTo (hB hw))
      ((isCompact_closedBall _ _).image_of_continuousOn (hGd.continuousOn.mono hB)), F.ev_mem hp] with z h1 h2
    by_contra! h3
    exact h1 ⟨κ (c i z), mem_closedBall_zero_iff.2 (h3.trans (le_max_left _ _)), hl h2⟩
  · filter_upwards [F.ev_mem hp] with z h2 using (mem_ball_zero_iff.1 (hκ.mapsTo h2)).trans ha

include hκ hκd hG hGd hl in
/-- The boundary values near one parameter. -/
theorem loc (hp : p ∈ A i) : ∃ (b : ℝ → ℂ) (N : Set ℝ), IsOpen N ∧ p ∈ N ∧ N ⊆ A i ∧ ContinuousOn b N ∧
    (∀ q ∈ N, ‖b q‖ = 1 ∧ map (κ ∘ c i) (𝓝[H] (Y i q : ℂ)) = 𝓝[ball 0 1] (b q) ∧ 𝓝[sphere 0 1] (b q) ≤ map b (𝓝 q)) ∧
    ∀ q₀ : ℂ, ‖q₀‖ = 1 → (∀ q ∈ N, b q ≠ q₀) → MonotoneOn (fun q => (mob q₀ (b q)).re) N := by
  obtain ⟨r, hr, hd, hm⟩ := F.reg i p hp
  have h1 : Y i '' A i ∈ 𝓝 (Y i p) := by
    rw [← nhds_map (F.Ao i) (F.Ym i) (F.Yc i) hp]; exact image_mem_map ((F.Ao i).mem_nhds hp)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  have hsub : H ∩ ball (Y i p : ℂ) (min r δ) ⊆ H ∩ ball (Y i p : ℂ) r := inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  obtain ⟨Ψ, ρ, hρ, hρr, h3, h4, h5⟩ := edge (ψ := κ ∘ c i) (x := Y i p) (lt_min hr hδ) (hκd.comp (hd.mono hsub) (hm.mono_left hsub))
    (fun z hz => mem_ball_zero_iff.1 (hκ.mapsTo (hm (hsub hz)))) fun t ht => by
      obtain ⟨q, hq, rfl⟩ := h2 (show t ∈ ball (Y i p) δ by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at ht
        exact ht.trans_le (min_le_right _ _))
      exact F.norm_lim hκ hG hGd hl hq
  refine ⟨fun q => Ψ (Y i q), A i ∩ Y i ⁻¹' Ioo (Y i p - ρ) (Y i p + ρ), (F.Yc i).isOpen_inter_preimage (F.Ao i) isOpen_Ioo,
    ⟨hp, by constructor <;> linarith⟩, inter_subset_left, h3.comp ((F.Yc i).mono inter_subset_left) fun q hq => hq.2,
    fun q hq => ?_, fun q₀ hq₀ hne => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := h4 _ hq.2
    refine ⟨k1, k2, k3.trans_eq ?_⟩
    rw [← nhds_map (F.Ao i) (F.Ym i) (F.Yc i) hq.1, Filter.map_map]; rfl
  · -- monotone on the values which are taken
    intro q hq q' hq' hqq
    refine h5 q₀ hq₀ (fun t ht => ?_) hq.2 hq'.2 ((F.Ym i).monotoneOn hq.1 hq'.1 hqq)
    obtain ⟨s, hs, rfl⟩ := h2 (show t ∈ ball (Y i p) δ by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := hρr.trans (min_le_right _ _)
      constructor <;> linarith [ht.1, ht.2])
    exact hne s ⟨hs, ht⟩

include hκ hκd hG hGd hl in
/-- **The boundary values of the Riemann map along the arc.** -/
theorem exists_bdry : ∃ b : ℝ → ℂ, (∀ i, ∀ p ∈ A i, map (κ ∘ c i) (𝓝[H] (Y i p : ℂ)) = 𝓝[ball 0 1] (b p)) ∧
    ∀ p ∈ P, ‖b p‖ = 1 ∧ ∃ N, IsOpen N ∧ p ∈ N ∧ N ⊆ P ∧ ContinuousOn b N ∧ 𝓝[sphere 0 1] (b p) ≤ map b (𝓝 p) ∧
      ∀ q₀ : ℂ, ‖q₀‖ = 1 → (∀ q ∈ P, b q ≠ q₀) → MonotoneOn (fun q => (mob q₀ (b q)).re) N := by
  classical
  have h1 : ∀ i, ∀ p ∈ A i, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ map (κ ∘ c i) (𝓝[H] (Y i p : ℂ)) = 𝓝[ball 0 1] ζ := fun i p hp => by
    obtain ⟨b, N, -, hpN, -, -, h, -⟩ := F.loc hκ hκd hG hGd hl hp
    exact ⟨b p, (h p hpN).1, (h p hpN).2.1⟩
  choose! β hβ1 hβ2 using h1
  have hloc : ∀ i, ∀ p ∈ A i, ContinuousAt (β i) p := fun i p hp => by
    obtain ⟨b, N, hNo, hpN, hNA, hbc, h, -⟩ := F.loc hκ hκd hG hGd hl hp
    refine (hbc.continuousAt (hNo.mem_nhds hpN)).congr ?_
    filter_upwards [hNo.mem_nhds hpN] with q hq
    exact eq_of_D (h q hq).1 ((h q hq).2.1.symm.trans (hβ2 i q (hNA hq)))
  have hcon : ∀ i j, ∀ p ∈ A i ∩ A j, p ≠ 0 → β i p = β j p := fun i j p hp hp0 => by
    obtain ⟨l, h, h', hN, k1, k2, k3⟩ := F.con i j p hp hp0
    have e1 : Tendsto (fun x => κ (c i (h x))) l (𝓝 (β i p)) :=
      (show Tendsto (κ ∘ c i) (𝓝[H] (Y i p : ℂ)) (𝓝 (β i p)) from (hβ2 i p hp.1).le.trans nhdsWithin_le_nhds).comp k1
    have e2 : Tendsto (fun x => κ (c j (h' x))) l (𝓝 (β j p)) :=
      (show Tendsto (κ ∘ c j) (𝓝[H] (Y j p : ℂ)) (𝓝 (β j p)) from (hβ2 j p hp.2).le.trans nhdsWithin_le_nhds).comp k2
    exact tendsto_nhds_unique e1 (e2.congr' (k3.mono fun x hx => congrArg κ hx.symm))
  have hcon' : ∀ i j, ∀ p ∈ A i ∩ A j, β i p = β j p := fun i j p hp => by
    by_cases hp0 : p = 0
    · subst hp0
      refine tendsto_nhds_unique (((hloc i 0 hp.1).tendsto).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
        ((((hloc j 0 hp.2).tendsto).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr' ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((F.Ao i).inter (F.Ao j)).mem_nhds hp)] with q h1 h2
      exact (hcon i j q h2 h1).symm
    · exact hcon i j p hp hp0
  have hidx : ∀ p ∈ P, ∃ i, p ∈ A i := fun p hp => (F.dir p hp p hp).imp fun _ h => h.1
  have hne : Nonempty ι := ⟨(hidx 0 F.P0).choose⟩
  choose! idx hidx using hidx
  have hb : ∀ i, ∀ p ∈ A i, β (idx p) p = β i p := fun i p hp => hcon' _ _ p ⟨hidx p (F.AP i hp), hp⟩
  refine ⟨fun p => β (idx p) p, fun i p hp => (hβ2 i p hp).trans (congrArg (fun ζ => 𝓝[ball 0 1] ζ) (hb i p hp).symm), fun p hp => ?_⟩
  have hpi := hidx p hp
  refine ⟨hβ1 _ p hpi, ?_⟩
  obtain ⟨b, N, hNo, hpN, hNA, hbc, h, hm⟩ := F.loc hκ hκd hG hGd hl hpi
  have he : ∀ q ∈ N, β (idx q) q = b q := fun q hq => by
    rw [hb _ q (hNA hq)]; exact (eq_of_D (h q hq).1 ((h q hq).2.1.symm.trans (hβ2 _ q (hNA hq)))).symm
  refine ⟨N, hNo, hpN, hNA.trans (F.AP _), hbc.congr he, ?_, fun q₀ hq₀ hne q hq q' hq' hqq => ?_⟩
  · show 𝓝[sphere 0 1] (β (idx p) p) ≤ _
    rw [he p hpN, Filter.map_congr (show (fun p => β (idx p) p) =ᶠ[𝓝 p] b by filter_upwards [hNo.mem_nhds hpN] with q hq using he q hq)]
    exact (h p hpN).2.2
  · show (mob q₀ (β (idx q) q)).re ≤ (mob q₀ (β (idx q') q')).re
    rw [he q hq, he q' hq']
    exact hm q₀ hq₀ (fun t ht => by rw [← he t ht]; exact hne t ((hNA.trans (F.AP _)) ht)) hq hq' hqq

end Fam
end IGBlueprint.Lib.N37_4Fin.Bd
