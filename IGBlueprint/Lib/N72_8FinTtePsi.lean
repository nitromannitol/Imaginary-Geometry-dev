import IGBlueprint.Lib.N72_8FinTteChi
import IGBlueprint.Lib.N72_8FinTteEps

/-!
# Node 72.8, `TubeExists`: the map of the tube

`exists_psi`: for a compact connected set `S` in an open set `N` the map `ψ` of the tube, with all facts which do not concern the window (`Psi`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

open IGBlueprint

/-- The map of the tube. -/
structure Psi (S N : Set ℂ) (ψ : ℂ → ℂ) (J : Set ℝ) (p : ℂ) (Γ : ℝ → ℂ) : Prop where
  ord : Ord ψ J p Γ
  diff : DifferentiableOn ℂ ψ H
  opn : IsOpen J
  mem : (0 : ℝ) ∈ J
  zero : ψ 0 = 0
  wall : {x : ℝ | x ∉ J ∧ ψ x ∉ H}.Finite
  tube : ∃ C : Set ℂ, IsCompact C ∧ C ⊆ N ∧ ∀ z ∈ Pc, ψ z ∈ C
  cov : ∀ z ∈ S, ∀ᶠ z' in 𝓝 z, (z' ∈ H → ∃ y ∈ H, ψ y = z') ∧ ∀ x : ℝ, (x : ℂ) = z' → ∃ y ∈ J, ψ y = x

theorem ofReal_ev {x : ℝ} {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 x, p t) : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), ∀ t : ℝ, (t : ℂ) = z → p t := by
  have h1 : Tendsto Complex.re (𝓝 (x : ℂ)) (𝓝 x) := by simpa using Complex.continuous_re.tendsto (x : ℂ)
  filter_upwards [h1.eventually h] with z hz t e
  rwa [← e, Complex.ofReal_re] at hz

/-- **The map of the tube exists.** -/
theorem exists_psi {S N : Set ℂ} (hS : IsCompact S) (hSc : IsConnected S) (h0 : (0 : ℂ) ∈ S) (hSH : S ⊆ {z | 0 ≤ z.im}) (hSC : IsConnected Sᶜ) (hN : IsOpen N) (hSN : S ⊆ N) :
    ∃ ψ J p Γ, Psi S N ψ J p Γ := by
  obtain ⟨Ω, δ, s, D⟩ := exists_dom hS hSc h0 hSH hSC hN hSN
  obtain ⟨K, G, b, R⟩ := exists_rm D.opn D.conn.isPreconnected D.conn.nonempty D.up D.sq
  have hSU : ∀ z ∈ S, z ∈ H → z ∈ Ω := fun z hz hz' => D.near z hz ⟨hz', mem_ball_self D.pos⟩
  have hSF : ∀ x : ℝ, (x : ℂ) ∈ S → x ∈ Flt Ω := fun x hx => ⟨δ, D.pos, D.near x hx⟩
  -- the intervals
  let T : Set ℝ := Complex.ofReal ⁻¹' S
  have hT : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded (hS.isClosed.preimage Complex.continuous_ofReal) ?_
    obtain ⟨M, hM⟩ := hS.isBounded.exists_norm_le
    exact isBounded_iff_forall_norm_le.2 ⟨M, fun x hx => by have := hM _ hx; rwa [Complex.norm_real] at this⟩
  obtain ⟨I, hI, hTI, hIW, hIfin⟩ := exists_int (W := Flt Ω ∩ Complex.ofReal ⁻¹' N) hT ((isOpen_flt Ω).inter (hN.preimage Complex.continuous_ofReal))
    fun x hx => ⟨hSF x hx, hSN hx⟩
  have hIF : I ⊆ Flt Ω := fun x hx => (hIW hx).1
  have h0T : (0 : ℝ) ∈ interior I := hTI (by show ((0 : ℝ) : ℂ) ∈ S; rwa [Complex.ofReal_zero])
  have h0I := interior_subset h0T
  have hne : I.Nonempty := ⟨0, h0I⟩
  have hKS : ∀ z ∈ S, z ∈ Clo Ω := fun z hz => by
    rcases eq_or_lt_of_le (show 0 ≤ z.im from hSH hz) with h | h
    · have e : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using h)
      exact Or.inr ⟨z.re, hSF _ (e.symm ▸ hz), e⟩
    · exact Or.inl (hSU z hz h)
  obtain ⟨ε, hε, hε1, hsz⟩ := R.exists_eps hIF (hS.image_of_continuousOn (R.contK.mono hKS)) (by
    rintro _ ⟨z, hz, rfl⟩
    rcases eq_or_lt_of_le (show 0 ≤ z.im from hSH hz) with h | h
    · have e : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using h)
      have h1 : z.re ∈ T := by show (z.re : ℂ) ∈ S; rw [e]; exact hz
      right; exact ⟨z.re, hTI h1, by rw [← R.real _ (hIF (interior_subset (hTI h1))), e]⟩
    · left; exact R.bij.mapsTo (hSU z hz h))
  obtain ⟨w, Γ, hw, hw1, g1, g2, g3, g4, g5⟩ := R.exists_path hI hIF D (hSH D.mem) hne hε hε1
  set A := b '' I with hA
  have hAs : A ⊆ sphere 0 1 := R.arc_sphere hIF
  have hsgA : ∀ a ∈ A, sg A ε a = 1 := fun a ha => by
    rw [sg, infDist_zero_of_mem ha, mul_zero, add_zero]; exact mem_sphere_zero_iff_norm.1 (hAs ha)
  have hb0 : b 0 ∈ A := ⟨0, h0I, rfl⟩
  obtain ⟨χ, c1, c2, c3, c4, c5, c6, c7, c8⟩ := exists_chi (hne.image b) hAs hε hε1 hw (hsgA _ hb0) fun h => by
    rw [← h, R.norm 0 (hIF h0I)] at hw1; exact lt_irrefl _ hw1
  have hreal : ∀ z ∈ Pc, z ∉ H → ((z.re : ℝ) : ℂ) = z := fun z hz hn => Complex.ext (by simp) (by
    rw [Complex.ofReal_im]; exact le_antisymm hz (not_lt.1 hn))
  have hstr : ∀ z ∈ H, sg A ε (χ z) < 1 := fun z hz => by
    have : χ z ∈ χ '' H := ⟨z, hz, rfl⟩
    rw [c4] at this; exact this
  have hle : ∀ z ∈ Pc, sg A ε (χ z) ≤ 1 := fun z hz => by
    by_cases h : z ∈ H
    · exact (hstr z h).le
    · rw [← hreal z hz h]; exact (c5 _).1.le
  have hnw : ∀ z ∈ Pc, χ z ≠ w := fun z hz e => by
    by_cases h : z ∈ H
    · have := hstr z h; rw [e, hw] at this; exact lt_irrefl _ this
    · rw [← hreal z hz h] at e; exact (c5 _).2 e
  have hcl : ∀ z ∈ Pc, χ z ∈ K '' Clo Ω := fun z hz => R.sg_clo hI hIF hne hε (hle z hz)
  have hball : ∀ z ∈ H, χ z ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.2 ((norm_le_sg hε _).trans_lt (hstr z hz))
  let ψ : ℂ → ℂ := fun z => G (χ z)
  let J : Set ℝ := {y | χ y ∈ b '' interior I}
  have hψc : ContinuousOn ψ Pc := R.contG.comp c1 hcl
  have hψi : InjOn ψ Pc := fun z hz z' hz' e => c2 hz hz' (R.injG (hcl z hz) (hcl z' hz') e)
  have hψH : MapsTo ψ H H := fun z hz => D.up (R.G_ball (hball z hz))
  have hψd : DifferentiableOn ℂ ψ H := R.diff.comp c3 hball
  have hJr : ∀ x ∈ J, ∃ y ∈ interior I, ψ x = (y : ℝ) := fun x ⟨y, hy, e⟩ => ⟨y, hy, by
    show G (χ x) = y
    rw [← e, R.G_b (hIF (interior_subset hy))]⟩
  have hψr : ∀ x ∈ J, (ψ x).im = 0 := fun x hx => by
    obtain ⟨y, -, e⟩ := hJr x hx
    rw [e, Complex.ofReal_im]
  have hJo : IsOpen J := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨y, hy, e⟩ := hx
    have h1 : ContinuousAt (fun t : ℝ => χ t) x := by
      have h3 : ContinuousOn (fun t : ℝ => χ t) univ := c1.comp Complex.continuous_ofReal.continuousOn fun t _ => by simp [Pc]
      exact h3.continuousAt univ_mem
    have h2 := R.near_b hIF hy
    rw [e] at h2
    filter_upwards [h1.eventually h2] with t ht
    exact (ht ε hε hε1).2 (c5 t).1
  have h0J : (0 : ℝ) ∈ J := by
    show χ ((0 : ℝ) : ℂ) ∈ b '' interior I
    rw [Complex.ofReal_zero, c8]; exact ⟨0, h0T, rfl⟩
  have hpos : ∀ x ∈ J, _ := fun x hx => flat_loc hψc hψi hψH hψd hJo hψr hx
  have hCloP : Clo Ω ⊆ Pc := by
    rintro z (h | ⟨x, -, rfl⟩)
    · exact H_sub_Pc (D.up h)
    · simp [Pc]
  have hO : Ord ψ J (G w) Γ :=
    { cont := hψc
      inj := hψi
      maps := hψH
      up := fun z hz => hCloP (R.G_mem (hcl z hz)).1
      lim := (R.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw1))).tendsto.comp c7
      loc := by
        rintro a (ha | ⟨x, hx, rfl⟩)
        · obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 isOpen_H a ha
          exact ⟨r, hr, ψ, hψd.mono h1, fun _ _ => rfl, QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H hψd (hψi.mono H_sub_Pc) ha⟩
        · exact (hpos x hx).1
      real := hψr
      pos := fun x hx => (hpos x hx).2
      path := g1
      zero := g2
      pH := g3
      off := fun t ht z hz => g4 t ht _ (hle z hz) (hnw z hz)
      inf := g5 }
  refine ⟨ψ, J, G w, Γ, hO, hψd, hJo, h0J, ?_, ?_, ?_, fun z hz => ?_⟩
  · show G (χ 0) = 0
    rw [c8, R.G_b (hIF h0I), Complex.ofReal_zero]
  · -- the ends of the intervals
    have h1 : InjOn (fun x : ℝ => χ x) univ := fun x _ y _ e => Complex.ofReal_injective (c2 (by simp [Pc]) (by simp [Pc]) e)
    refine ((hIfin.image b).preimage (h1.mono (subset_univ _))).subset fun x hx => ?_
    show χ x ∈ b '' (I \ interior I)
    rcases R.sg_mem hI hIF hne hε (v := χ x) (c5 x).1.le with h | ⟨y, hy, e⟩
    · exact absurd (D.up (R.G_ball h)) hx.2
    · exact ⟨y, ⟨hy, fun h => hx.1 ⟨y, h, e⟩⟩, e⟩
  · -- the image lies in a compact part of the open set
    have hZ : IsCompact {v | sg A ε v ≤ 1} := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_le (sg_cont _ _) continuous_const)
      fun v hv => mem_closedBall_zero_iff.2 ((norm_le_sg hε v).trans hv)
    refine ⟨G '' {v | sg A ε v ≤ 1}, hZ.image_of_continuousOn (R.contG.mono fun v hv => R.sg_clo hI hIF hne hε hv), ?_, fun z hz => ⟨_, hle z hz, rfl⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    rcases R.sg_mem hI hIF hne hε hv with h | ⟨y, hy, rfl⟩
    · exact D.sub (R.G_ball h)
    · rw [R.G_b (hIF hy)]; exact (hIW hy).2
  · -- the image has all points near `S`
    have hback : ∀ z' ∈ Ω, sg A ε (K z') < 1 → ∃ y ∈ H, ψ y = z' := fun z' h1 h2 => by
      have : K z' ∈ χ '' H := by rw [c4]; exact h2
      obtain ⟨y, hy, e⟩ := this
      exact ⟨y, hy, by show G (χ y) = z'; rw [e]; exact R.left _ (Or.inl h1)⟩
    by_cases hzH : z ∈ H
    · have hzU := hSU z hz hzH
      have h1 : ContinuousAt K z := (R.contK.mono subset_union_left).continuousAt (D.opn.mem_nhds hzU)
      have h2 : K z ∈ Str A ε := hsz _ ⟨z, hz, rfl⟩ (mem_ball_zero_iff.1 (R.bij.mapsTo hzU))
      filter_upwards [D.opn.mem_nhds hzU, h1.preimage_mem_nhds ((str_open A ε).mem_nhds h2)] with z' h3 h4
      exact ⟨fun _ => hback z' h3 h4, fun x e => absurd h3 (e ▸ flt_notMem D.up x)⟩
    · have e := hreal z (hSH hz) hzH
      have hxT : z.re ∈ T := by show (z.re : ℂ) ∈ S; rw [e]; exact hz
      have hxI := hTI hxT
      have hxF := hIF (interior_subset hxI)
      rw [← e]
      have h1 : Tendsto K (𝓝[Clo Ω] (z.re : ℂ)) (𝓝 (b z.re)) := by
        have := (R.contK _ (Rmp.flt_clo R hxF)).tendsto
        rwa [R.real _ hxF] at this
      have h2 := eventually_nhdsWithin_iff.1 (h1.eventually (R.near_b hIF hxI))
      have h3 := eventually_nhdsWithin_iff.1 (flt_ev hxF)
      filter_upwards [h2, h3, ofReal_ev (isOpen_interior.mem_nhds hxI)] with z' k1 k2 k3
      refine ⟨fun h4 => hback z' (k2 h4) ((k1 (Or.inl (k2 h4)) ε hε hε1).1 (mem_ball_zero_iff.1 (R.bij.mapsTo (k2 h4)))), fun x hx => ?_⟩
      have k4 : x ∈ interior I := k3 x hx
      have k5 : b x ∈ A := ⟨x, interior_subset k4, rfl⟩
      obtain ⟨y, hy⟩ := c6 (b x) (hsgA _ k5) fun h => by
        rw [← h, R.norm x (hIF (interior_subset k4))] at hw1; exact lt_irrefl _ hw1
      refine ⟨y, ⟨x, k4, hy.symm⟩, ?_⟩
      show G (χ y) = x
      rw [hy, R.G_b (hIF (interior_subset k4))]

end IGBlueprint.Lib.N72_8Fin.Tsn.Tte
