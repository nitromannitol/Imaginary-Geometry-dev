import MoT.S16C7A
import MoT.S05M7
import MoT.S16C5C
import MoT.Anc_12_1
import MoT.Item15Def

/-!
# 16.C7: uniqueness with a competing continuous curve

Text: `paper/parts/22-zip.tex`, lines 817-861 ("Uniqueness even with a competing continuous curve").

* `landing`: a bank point lands at the prescribed point of the path at ALL times, if it does so at a dense set of times.
* `uniqueness`: the statement of 16.C7.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint MoT.Anc

namespace MoT.S16C7

/-- **Density gives all landings** (22-zip 846, "Continuity now gives the prescribed landings"). `u` is the clock on the bank `s` of a map `g`
which is continuous up to the boundary. -/
theorem landing {p : ℝ → Sph} (hp : ContinuousOn p unitInterval) {g : SphereMap} (hg : ContinuousOn g (closure half)) (s : Side) {u : ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hu : ContinuousOn u (Ioi 0)) (hm : StrictMonoOn u (Ioi 0)) (hi : u '' Ioi 0 = Ioo a b) {T : Set ℝ}
    (hT : Ioo (0 : ℝ) 1 ⊆ closure T)
    (hl : ∀ x, 0 < x → u x ∈ T → Tendsto g (𝓝[half] realPt (s.sign * x)) (𝓝 (p (u x)))) {x : ℝ} (hx : 0 < x) :
    g (realPt (s.sign * x)) = p (u x) := by
  have hsub : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha hb
  have hmem : ∀ y, 0 < y → u y ∈ Ioo a b := fun y hy => hi ▸ mem_image_of_mem u hy
  have hrc : Continuous fun y : ℝ => realPt (s.sign * y) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have h1 : ContinuousOn (fun y : ℝ => g (realPt (s.sign * y))) (Ioi 0) :=
    hg.comp hrc.continuousOn fun y _ => (Lib.N4_5B.realPt_mem_frontier _).1
  have h2 : ContinuousOn (fun y => p (u y)) (Ioi 0) := hp.comp hu fun y hy => Ioo_subset_Icc_self (hsub (hmem y hy))
  have h3 : EqOn (fun y : ℝ => g (realPt (s.sign * y))) (fun y => p (u y)) (Ioi 0 ∩ u ⁻¹' T) := fun y hy => by
    have h4 := Lib.N4_5B.realPt_mem_frontier (s.sign * y)
    have : (𝓝[half] realPt (s.sign * y)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h4.1
    exact tendsto_nhds_unique ((hg _ h4.1).mono_left (nhdsWithin_mono _ subset_closure)) (hl y hy.1 hy.2)
  have h5 : x ∈ closure (Ioi 0 ∩ u ⁻¹' T) := by
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨c, d, hcd, hcdO⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hO.inter isOpen_Ioi).mem_nhds ⟨hxO, hx⟩)
    -- the times of a small interval around `x` contain an interval
    obtain ⟨y, hxy, hyd⟩ := exists_between hcd.2
    have hy : 0 < y := hx.trans hxy
    have h6 := hm hx hy hxy
    have h7 : (Ioo (u x) (u y)).Nonempty := nonempty_Ioo.2 h6
    have h8 : Ioo (u x) (u y) ⊆ Ioo a b := fun t ht => ⟨(hmem x hx).1.trans ht.1, ht.2.trans (hmem y hy).2⟩
    obtain ⟨t, ht⟩ := h7
    obtain ⟨t', ht', htT⟩ := mem_closure_iff.1 (hT (hsub (h8 ht))) _ isOpen_Ioo ht
    obtain ⟨z, hz, rfl⟩ : t' ∈ u '' Ioi 0 := hi ▸ h8 ht'
    have h9 : x < z := (hm.lt_iff_lt hx hz).1 ht'.1
    have h10 : z < y := (hm.lt_iff_lt hz hy).1 ht'.2
    exact ⟨z, (hcdO ⟨hcd.1.trans h9, h10.trans hyd⟩).1, hz, htT⟩
  have h11 : x ∈ closure (Ioi 0 ∩ u ⁻¹' T) ∩ Ioi 0 := ⟨h5, hx⟩
  have hne : (𝓝[Ioi 0 ∩ u ⁻¹' T] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h5
  have e1 : Tendsto (fun y : ℝ => g (realPt (s.sign * y))) (𝓝[Ioi 0 ∩ u ⁻¹' T] x) (𝓝 (g (realPt (s.sign * x)))) :=
    (h1 x hx).mono_left (nhdsWithin_mono _ inter_subset_left)
  have e2 : Tendsto (fun y => p (u y)) (𝓝[Ioi 0 ∩ u ⁻¹' T] x) (𝓝 (p (u x))) := (h2 x hx).mono_left (nhdsWithin_mono _ inter_subset_left)
  exact tendsto_nhds_unique (e1.congr' (eventually_nhdsWithin_of_forall h3)) e2

/-- Two components with a common point are equal. -/
theorem comp_eq {A U V : Region} (hU : IsComp A U) (hV : IsComp A V) {x : Sph} (h : x ∈ U) (h' : x ∈ V) : U = V := by
  obtain ⟨z, -, rfl⟩ := hU
  obtain ⟨w, -, rfl⟩ := hV
  exact (connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm

theorem comp_sub {A U : Region} (hU : IsComp A U) : U ⊆ A := by
  obtain ⟨z, -, rfl⟩ := hU
  exact connectedComponentIn_subset _ _

/-- **`Φ = g ∘ f⁻¹` is holomorphic on the image of `f`**, for two conformal maps `f`, `g` of the half-plane with finite values. -/
theorem quotient_holo {f g Φ : SphereMap} {U V : Region} (hf : IsUniformization f half U) (hU : pole ∉ U) (hg : IsUniformization g half V)
    (hV : pole ∉ V) (h : EqOn (Φ ∘ f) g half) {z : ℂ} (hz : pt z ∈ U) : DifferentiableAt ℂ (localCoord Φ) z := by
  obtain ⟨f1, f2, f3⟩ := S05M7.chart_facts hf hU
  obtain ⟨-, g2, -⟩ := S05M7.chart_facts hg hV
  have hUo : IsOpen (pt ⁻¹' U) := hf.2.1.1.preimage OnePoint.continuous_coe
  have h1 := Lib.N79_1Ring.differentiableOn_invFunOn S05M7.isOpen_H f2 f3.injOn
  rw [f3.image_eq] at h1
  have hinv : ∀ w ∈ pt ⁻¹' U, Function.invFunOn (localCoord f) H w ∈ H ∧ localCoord f (Function.invFunOn (localCoord f) H w) = w :=
    fun w hw => ⟨Function.invFunOn_mem (f3.surjOn hw), Function.invFunOn_eq (f3.surjOn hw)⟩
  have h2 : DifferentiableOn ℂ (localCoord g ∘ Function.invFunOn (localCoord f) H) (pt ⁻¹' U) := g2.comp h1 fun w hw => (hinv w hw).1
  refine (h2.congr fun w hw => ?_).differentiableAt (hUo.mem_nhds hz)
  obtain ⟨i1, i2⟩ := hinv w hw
  show value (Φ (pt w)) = value (g (pt _))
  rw [← h (S05M7.pt_half i1), Function.comp_apply, ← f1 _ i1, i2]

/-- **16.C7, uniqueness with a competing continuous curve** (text 22-zip 817-861). A competitor (continuous path from
`0` to `∞`, conformal maps of the input disks onto distinct components, both banks landing at a dense set of times) is the sample up to
`z ↦ a z`, if the ray is locally removable off `0`. -/
theorem uniqueness {γ : ℝ} {q : Dec ⊤ 1} {d : CutData} (hd : IsSlitCut γ q d) (hg : Sk16.SlitGeometry (q.2 0) d)
    (hr : LocRem {0}ᶜ (q.2 0).finiteTrace) {p : ℝ → Sph} {G : ℕ → SphereMap} (hC : ConeCompetitor d p G) :
    ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p u = atInfinity (mulChart a) ((q.2 0).run u)) ∧
      ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half := by
  -- the maps extend
  have hex : ∀ m, ∃ g : SphereMap, (d.out m).isSome → EqOn g (G m) half ∧ ∃ V, IsComp (p '' unitInterval)ᶜ V ∧ Extended g half V := fun m => by
    by_cases hm : (d.out m).isSome
    · obtain ⟨V, hV, hu⟩ := hC.conf m hm
      obtain ⟨g, h1, h2, -⟩ := S05M7.exists_extension_path zero_le_one hC.cont hV (Or.inl rfl) hu
      exact ⟨g, fun _ => ⟨h1, V, hV, h2⟩⟩
    · exact ⟨id, fun h => absurd h hm⟩
  choose g hgG V hV using hex
  have himg : ∀ m (hm : (d.out m).isSome), g m '' half = V m hm := fun m hm => (hV m hm).2.1.2.2.1.image_eq
  have hdist : ∀ m m', (d.out m).isSome → (d.out m').isSome → g m '' half = g m' '' half → m = m' := fun m m' hm hm' h =>
    hC.distinct m m' hm hm' (by rwa [← (hgG m hm).image_eq, ← (hgG m' hm').image_eq])
  -- the banks land at all times
  obtain ⟨T, -, hT, hl⟩ := hC.land
  have hland : ∀ s m x, (d.out m).isSome → 0 < x → g m (realPt (s.sign * x)) = p ((d.piece m).u s x) := fun s m x hm hx => by
    obtain ⟨h0, -, h1, hu, hmo, hi, -⟩ := ((Sk16.piece_of hd hm).1.2 s).2
    exact landing hC.cont (hV m hm).2.2 s h0 h1 hu hmo hi hT
      (fun y hy hyT => (hl s m y hm hy hyT).congr' (eventually_nhdsWithin_of_forall fun z hz => (hgG m hm hz).symm)) hx
  -- the images shrink
  have hsmall : ∀ ε > 0, {m | (d.out m).isSome ∧ ε < sDiam (g m '' half)}.Finite := fun ε hε =>
    S16C5.n16_C5a hC.cont (I := {m | (d.out m).isSome}) (fun m hm => (hV m hm).2.2) (fun m hm => ⟨V m hm, (hV m hm).1, (hV m hm).2.1⟩)
      (fun m hm m' hm' h => hdist m m' hm hm' h) (J := fun s m => Ioo ((d.piece m).a s) ((d.piece m).b s))
      (fun s m hm => ⟨fun t ht => by
        obtain ⟨-, -, h0, h1⟩ := Sk16.piece_run hd hm s one_pos
        exact ⟨h0.trans ht.1.le, ht.2.le.trans h1⟩, ordConnected_Ioo⟩)
      (fun s m hm m' hm' hne => by
        rcases lt_trichotomy (lab d.out m) (lab d.out m') with h | h | h
        · exact disjoint_left.2 fun t h1 h2 => absurd (hg.apart m m' hm hm' h s) (not_le.2 (h2.1.trans h1.2))
        · exact absurd (hg.labels m m' hm hm' h) hne
        · exact disjoint_left.2 fun t h1 h2 => absurd (hg.apart m' m hm' hm h s) (not_le.2 (h1.1.trans h2.2)))
      (fun s m hm x hx => ⟨_, (Sk16.piece_run hd hm s hx).2.1, hland s m x hm hx⟩) hε
  -- the map of the spheres
  obtain ⟨Φ, hΦ, hΦp, hΦg⟩ := S16C5.n16_C5b hd hg hC.cont (fun m hm => (hV m hm).2.2) hland hsmall
  have hhalf : ∀ m, (d.out m).isSome → EqOn (Φ ∘ (d.piece m).F) (g m) half := fun m hm => (hΦg m hm).mono subset_closure
  -- off the ray: every point is in one piece
  have hoff : ∀ z, z ∉ (q.2 0).finiteTrace → ∃ m, ∃ _ : (d.out m).isSome, pt z ∈ (d.piece m).U := fun z hz => by
    obtain ⟨m, ⟨hm, hU⟩, -⟩ := hg.comps _ ⟨pt z, hz, rfl⟩
    exact ⟨m, hm, hU ▸ mem_connectedComponentIn hz⟩
  have hpU : ∀ m, (d.out m).isSome → pole ∉ (d.piece m).U := fun m hm h => comp_sub (Sk16.piece_comp hd hg hm) h (Sk16.pole_mem_trace hg)
  have hpI : pole ∈ p '' unitInterval := ⟨1, unitInterval.one_mem, hC.finish⟩
  have hpV : ∀ m hm, pole ∉ V m hm := fun m hm h => comp_sub (hV m hm).1 h hpI
  have hval : ∀ m (hm : (d.out m).isSome) x, x ∈ (d.piece m).U → ∃ y ∈ half, (d.piece m).F y = x ∧ Φ x = g m y ∧ Φ x ∈ V m hm :=
    fun m hm x hx => by
      obtain ⟨y, hy, rfl⟩ := (Sk16.piece_ext hd hm).1.2.2.1.surjOn hx
      have h1 : Φ ((d.piece m).F y) = g m y := hhalf m hm hy
      exact ⟨y, hy, rfl, h1, h1 ▸ (hV m hm).2.1.2.2.1.mapsTo hy⟩
  have h0 : Φ (pt 0) = pt 0 := by
    have h := hΦp 0 unitInterval.zero_mem
    rwa [((hg.ends 0 unitInterval.zero_mem).1).2 rfl, hC.start] at h
  have h1 : Φ pole = pole := by
    have h := hΦp 1 unitInterval.one_mem
    rwa [((hg.ends 1 unitInterval.one_mem).2).2 rfl, hC.finish] at h
  obtain ⟨a, ha, he⟩ := similarity (Lib.ChartChoice.isClosed_finiteTrace (q.2 0)) hr.whole hΦ h0 h1
    (fun z hz w h => by
      obtain ⟨m, hm, hzU⟩ := hoff z hz
      obtain ⟨y, hy, hyz, hy1, hy2⟩ := hval m hm _ hzU
      by_cases hw : w ∈ (q.2 0).finiteTrace
      · obtain ⟨t, ht, htw⟩ := hw
        exact absurd ⟨t, ht, by rw [← hΦp t ht, htw, h]⟩ (comp_sub (hV m hm).1 hy2)
      · obtain ⟨m', hm', hwU⟩ := hoff w hw
        obtain ⟨y', hy', hyw, hy1', hy2'⟩ := hval m' hm' _ hwU
        obtain rfl : m = m' := hdist m m' hm hm' (by
          rw [himg m hm, himg m' hm']; exact comp_eq (hV m hm).1 (hV m' hm').1 hy2 (h ▸ hy2'))
        have h2 : y = y' := (hV m hm).2.1.2.2.1.injOn hy hy' (hy1.symm.trans (h.trans hy1'))
        exact OnePoint.coe_injective (hyz.symm.trans ((congrArg _ h2).trans hyw)))
    (fun z hz h => by
      obtain ⟨m, hm, hzU⟩ := hoff z hz
      obtain ⟨-, -, -, -, h2⟩ := hval m hm _ hzU
      exact hpV m hm (h ▸ h2))
    (fun z hz => by
      obtain ⟨m, hm, hzU⟩ := hoff z hz
      exact quotient_holo (Sk16.piece_ext hd hm).1 (hpU m hm) (hV m hm).2.1 (hpV m hm) (hhalf m hm) hzU)
  refine ⟨a, ha, fun u hu => ?_, fun m hm z hz => ?_⟩
  · rw [← hΦp u hu, he]
  · rw [← hgG m hm hz, ← hhalf m hm hz, he]

end MoT.S16C7
