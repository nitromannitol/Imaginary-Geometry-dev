import IGBlueprint.Lib.N11_4SsnMid
import IGBlueprint.Lib.N11_4ChartChange

/-! # Node 11.4, the middle of a walk: a piece of the boundary of the domain on the line of its chart

For both ends of the walk. No labels and no states: `φ` is a chart of the lane, injective on the closed half plane, `U` a component of the half plane off `F ∪ K`, where
`K` is closed (the path) and `F` misses the lane (the two flanks), `U ⊆ V = φ '' half`, and `f` a chart of `U`.

* `Beside φ U u`: near `u` the lane belongs to `U`. `beside_spread`: this goes along a connected set off `K`.
* `Beside.uniq`, `Beside.exists`: then `φ u` has exactly one preimage under `f` in the closed half plane; it lies on the line if `u` does (`Beside.line`).
* `bank_line`: a curve of such points which begins at `f pole` is run on one side of the line, from the pole towards `0`, strictly monotone and without gaps. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Ssn

variable {φ f : SphereMap} {U V : Region} {F K : Set Sph} {u v v' : Sph}

/-- Near `u` the points of the lane belong to `U`. -/
def Beside (φ : SphereMap) (U : Region) (u : Sph) : Prop := ∀ᶠ w in 𝓝[half] u, φ w ∈ U

theorem nb (hu : u ∈ closure half) : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu

/-- Off `K` a point is beside `U` or beside its complement. -/
theorem beside_or (hφ : Extended φ half V) (hK : IsClosed K) (hU : IsComp (half \ (F ∪ K)) U) (hV : V ⊆ half \ F) (hu : u ∈ closure half) (hn : φ u ∉ K) :
    Beside φ U u ∨ ∀ᶠ w in 𝓝[half] u, φ w ∉ U := by
  have h1 : {w | φ w ∉ K} ∈ 𝓝[half] u :=
    ((hφ.2 u hu).mono_left (nhdsWithin_mono _ subset_closure)).eventually (hK.isOpen_compl.mem_nhds hn)
  obtain ⟨W, w1, w2, w3, w4⟩ := half_local h1
  have h2 : φ '' W ⊆ half \ (F ∪ K) := by
    rintro _ ⟨w, hw, rfl⟩
    have h3 := hV (hφ.1.2.2.1.mapsTo (w4 hw))
    exact ⟨h3.1, fun h4 => h4.elim h3.2 (w1 hw)⟩
  have h3 : IsPreconnected (φ '' W) := w3.image _ (hφ.2.mono (w4.trans subset_closure))
  by_cases hm : (φ '' W ∩ U).Nonempty
  · exact Or.inl (mem_of_superset w2 fun w hw => comp_max hU h3 h2 hm (mem_image_of_mem φ hw))
  · exact Or.inr (mem_of_superset w2 fun w hw h4 => hm ⟨φ w, mem_image_of_mem φ hw, h4⟩)

/-- **Along a connected set off `K`** all points are beside `U` if one is. -/
theorem beside_spread (hφ : Extended φ half V) (hK : IsClosed K) (hU : IsComp (half \ (F ∪ K)) U) (hV : V ⊆ half \ F) {E : Set Sph} (hE : IsPreconnected E)
    (hc : E ⊆ closure half) (hn : ∀ u ∈ E, φ u ∉ K) (hu : u ∈ E) (h : Beside φ U u) (hv : v ∈ E) : Beside φ U v := by
  have opn : ∀ Q : Sph → Prop, IsOpen {u : Sph | ∀ᶠ w in 𝓝[half] u, Q w} := fun Q => by
    refine isOpen_iff_mem_nhds.2 fun r hr => ?_
    obtain ⟨O, hO, hp, hOb⟩ := mem_nhdsWithin.1 hr
    exact mem_of_superset (hO.mem_nhds hp) fun r' hr' => mem_nhdsWithin.2 ⟨O, hO, hr', hOb⟩
  by_contra hb
  obtain ⟨w, hw, h1, h2⟩ := hE _ _ (opn fun w => φ w ∈ U) (opn fun w => φ w ∉ U) (fun w hw => beside_or hφ hK hU hV (hc hw) (hn w hw)) ⟨u, hu, h⟩
    ⟨v, hv, (beside_or hφ hK hU hV (hc hv) (hn v hv)).resolve_left hb⟩
  have := nb (hc hw)
  obtain ⟨y, h3, h4⟩ := (Filter.Eventually.and (show ∀ᶠ w in 𝓝[half] w, φ w ∈ U from h1) (show ∀ᶠ w in 𝓝[half] w, φ w ∉ U from h2)).exists
  exact h4 h3

/-- **The beginning**: a point of the chart of `U` over `φ u`. -/
theorem beside_of (hφ : Extended φ half V) (hi : InjOn φ (closure half)) (hf : Extended f half U) (hUV : U ⊆ V) (hK : IsClosed K) (hU : IsComp (half \ (F ∪ K)) U)
    (hV : V ⊆ half \ F) (hu : u ∈ closure half) (hn : φ u ∉ K) (hv : v ∈ closure half) (e : f v = φ u) : Beside φ U u := by
  refine (beside_or hφ hK hU hV hu hn).resolve_right fun hbad => ?_
  obtain ⟨O, hO, hp, hOb⟩ := mem_nhdsWithin.1 hbad
  obtain ⟨N, hN, hN0, hNp⟩ := pull hφ hi hu hO hp
  have h1 : ∀ᶠ w in 𝓝[half] v, f w ∈ N := ((hf.2 v hv).mono_left (nhdsWithin_mono _ subset_closure)).eventually (hN.mem_nhds (e ▸ hN0))
  have := nb hv
  obtain ⟨w, hw, hw'⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 : f w ∈ U := hf.1.2.2.1.mapsTo hw'
  obtain ⟨y, hy, e⟩ := hNp _ ⟨hw, hUV h2⟩
  exact hOb ⟨hy.2, hy.1⟩ (e.symm ▸ h2)

/-- **One preimage.** -/
theorem Beside.uniq (h : Beside φ U u) (hφ : Extended φ half V) (hi : InjOn φ (closure half)) (hf : Extended f half U) (hUV : U ⊆ V)
    (hV : V ⊆ half) (hu : u ∈ closure half) (hv : v ∈ closure half) (hv' : v' ∈ closure half) (e : f v = φ u) (e' : f v' = φ u) : v = v' := by
  refine fibre_unique_of_local hf (fun p hp => hV (hUV hp)) (p := φ u) (fun s hs => ?_) hv hv' e e'
  have h1 : Tendsto φ (𝓝[half] u) (𝓝[U] φ u) :=
    tendsto_nhdsWithin_iff.2 ⟨(hφ.2 u hu).mono_left (nhdsWithin_mono _ subset_closure), h⟩
  obtain ⟨W, w1, w2, w3, w4⟩ := half_local (h1 hs)
  refine ⟨φ '' W, image_subset_iff.2 w1, ?_, w3.image _ (hφ.2.mono (w4.trans subset_closure))⟩
  obtain ⟨O, hO, hp, hOb⟩ := mem_nhdsWithin.1 w2
  obtain ⟨N, hN, hN0, hNp⟩ := pull hφ hi hu hO hp
  refine mem_nhdsWithin.2 ⟨N, hN, hN0, fun p hp => ?_⟩
  obtain ⟨w, hw, e⟩ := hNp p ⟨hp.1, hUV hp.2⟩
  exact ⟨w, hOb ⟨hw.2, hw.1⟩, e⟩

theorem Beside.exists (h : Beside φ U u) (hφ : Extended φ half V) (hf : Extended f half U) (hu : u ∈ closure half) : ∃ v ∈ closure half, f v = φ u := by
  have hC : IsClosed (f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hf.2).isClosed
  have := nb hu
  refine hC.mem_of_tendsto ((hφ.2 u hu).mono_left (nhdsWithin_mono _ subset_closure)) (h.mono fun w hw => ?_)
  obtain ⟨y, hy, e⟩ := hf.1.2.2.1.surjOn hw
  exact ⟨y, subset_closure hy, e⟩

/-- A point of the line of `φ` has its preimages on the line of `f`, or at the pole. -/
theorem off_half (hφ : Extended φ half V) (hi : InjOn φ (closure half)) (hf : Extended f half U) (hUV : U ⊆ V) (hu : u ∈ closure half) (hu' : u ∉ half)
    (e : f v = φ u) : v ∉ half := fun hv => by
  obtain ⟨y, hy, e'⟩ := hφ.1.2.2.1.surjOn (hUV (hf.1.2.2.1.mapsTo hv))
  exact hu' (hi (subset_closure hy) hu (e'.trans e) ▸ hy)

theorem line_or (hv : v ∈ closure half) (hv' : v ∉ half) : v = pole ∨ ∃ x : ℝ, v = realPt x := by
  by_contra h
  push Not at h
  induction v using OnePoint.rec with
  | infty => exact h.1 rfl
  | coe w =>
    have h1 : 0 ≤ w.im := N9_3.im_nonneg_of_mem_closure_half hv
    rcases h1.eq_or_lt with h2 | h2
    · exact h.2 w.re (congrArg pt (Complex.ext rfl h2.symm))
    · exact hv' ⟨w, h2, rfl⟩

/-! ### A curve on the line -/

/-- **A curve of points with one preimage each**, which begins at `f pole`, on the side `t` of the line. -/
theorem bank_line (hf : ContinuousOn f (closure half)) {c : ℝ → Sph} {τ : ℝ} (hτ : 0 < τ) (cc : ContinuousOn c (Icc 0 τ)) (t : Side) (h0 : f pole = c 0)
    (ex : ∀ r ∈ Ioo 0 τ, ∃ x : ℝ, 0 < x ∧ f (realPt (t.sign * x)) = c r)
    (un : ∀ r ∈ Ico 0 τ, ∀ v ∈ closure half, ∀ v' ∈ closure half, f v = c r → f v' = c r → v = v') (ic : InjOn c (Ico 0 τ)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioc 0 τ) ∧ StrictAntiOn g (Ioc 0 τ) ∧ 0 ≤ g τ ∧ (∀ r ∈ Ioo 0 τ, 0 < g r) ∧ (∀ r ∈ Ioc 0 τ, f (realPt (t.sign * g r)) = c r) ∧
      ∀ r ∈ Ioc 0 τ, ∀ m, g r ≤ m → ∃ r' ∈ Ioc 0 r, g r' = m := by
  have tt : t.sign * t.sign = 1 := by cases t <;> norm_num [Side.sign]
  have tn : t.sign ≠ 0 := fun h => by rw [h] at tt; norm_num at tt
  have cl : ∀ x : ℝ, realPt x ∈ closure half := N11_4Rtw.real_cl
  have hp : (pole : Sph) ∈ closure half := N4_5.pole_mem_closure_half
  have rI : ∀ {x y : ℝ}, realPt x = realPt y → x = y := fun h => Complex.ofReal_injective (OnePoint.coe_injective h)
  choose! g gp ge using ex
  -- the preimage depends continuously on the time
  have cont : ∀ r ∈ Ico 0 τ, ∀ v ∈ closure half, f v = c r → ∀ O, IsOpen O → v ∈ O → ∀ᶠ r' in 𝓝[Ioo 0 τ] r, realPt (t.sign * g r') ∈ O := by
    intro r hr v hv e O hO hvO
    have hC : IsClosed (f '' (closure half \ O)) := ((isClosed_closure.sdiff hO).isCompact.image_of_continuousOn (hf.mono sdiff_subset)).isClosed
    have h1 : c r ∉ f '' (closure half \ O) := by
      rintro ⟨w, hw, e'⟩; exact hw.2 (un r hr w hw.1 v hv e' e ▸ hvO)
    have h2 := ((cc r ⟨hr.1, hr.2.le⟩).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := τ))).eventually (hC.isOpen_compl.mem_nhds h1)
    filter_upwards [h2, self_mem_nhdsWithin] with r' h3 h4
    by_contra h5
    exact h3 ⟨_, ⟨cl _, h5⟩, ge r' h4⟩
  have gc : ContinuousOn g (Ioo 0 τ) := by
    intro r hr
    have h1 : Tendsto (fun r' => realPt (t.sign * g r')) (𝓝[Ioo 0 τ] r) (𝓝 (realPt (t.sign * g r))) :=
      tendsto_nhds.2 fun O hO hv => cont r ⟨hr.1.le, hr.2⟩ _ (cl _) (ge r hr) O hO hv
    have h2 : ContinuousAt value (realPt (t.sign * g r)) := by
      rw [show (realPt (t.sign * g r)) = pt ((t.sign * g r : ℝ) : ℂ) from rfl]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    have h3 := (Complex.continuous_re.tendsto _).comp (h2.tendsto.comp h1)
    have h4 := h3.const_mul t.sign
    have h5 : ∀ x : ℝ, t.sign * (value (realPt (t.sign * x))).re = x := fun x => by
      show t.sign * (((t.sign * x : ℝ) : ℂ)).re = x
      rw [Complex.ofReal_re, ← mul_assoc, tt, one_mul]
    refine Tendsto.congr (fun r' => h5 (g r')) ?_
    rw [← h5 (g r)]
    exact h4
  have big : ∀ M : ℝ, ∀ r ∈ Ioo 0 τ, ∃ r₀ ∈ Ioo 0 r, M < g r₀ := by
    intro M r hr
    have hO : IsOpen ((fun x : ℝ => realPt x) '' Icc (-|M|) |M|)ᶜ := by
      have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
      exact (isCompact_Icc.image hc).isClosed.isOpen_compl
    have h1 := cont 0 ⟨le_rfl, hτ⟩ pole hp h0 _ hO (by rintro ⟨x, -, e⟩; exact OnePoint.coe_ne_infty _ e)
    have h2 : ∀ᶠ r' in 𝓝[Ioo 0 τ] (0 : ℝ), r' < r := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.1)
    have : (𝓝[Ioo 0 τ] (0 : ℝ)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hτ]; infer_instance
    obtain ⟨r₀, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    refine ⟨r₀, ⟨h5.1, h4⟩, ?_⟩
    by_contra h6
    refine h3 ⟨_, abs_le.1 ?_, rfl⟩
    have h7 : |t.sign| = 1 := by cases t <;> norm_num [Side.sign]
    rw [abs_mul, h7, one_mul, abs_of_pos (gp r₀ h5)]
    exact (not_lt.1 h6).trans (le_abs_self M)
  have gi : InjOn g (Ioo 0 τ) := fun r hr r' hr' e =>
    ic ⟨hr.1.le, hr.2⟩ ⟨hr'.1.le, hr'.2⟩ (by rw [← ge r hr, ← ge r' hr', e])
  have cov : ∀ r ∈ Ioo 0 τ, ∀ m, g r ≤ m → ∃ r' ∈ Ioc 0 r, g r' = m := by
    intro r hr m hm
    obtain ⟨r₀, h1, h2⟩ := big m r hr
    obtain ⟨r', h3, h4⟩ := intermediate_value_Icc' h1.2.le (gc.mono fun x hx => ⟨h1.1.trans_le hx.1, hx.2.trans_lt hr.2⟩) ⟨hm, h2.le⟩
    exact ⟨r', ⟨h1.1.trans_le h3.1, h3.2⟩, h4⟩
  have ga : StrictAntiOn g (Ioo 0 τ) := by
    intro r hr r' hr' h
    by_contra h1
    obtain ⟨r'', h2, h3⟩ := cov r hr (g r') (not_lt.1 h1)
    exact absurd (gi ⟨h2.1, h2.2.trans_lt hr.2⟩ hr' h3) (h2.2.trans_lt h).ne
  -- the last point
  set l := sInf (g '' Ioo 0 τ) with hl
  have bdd : BddBelow (g '' Ioo 0 τ) := ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact (gp r hr).le⟩
  have ne : (Ioo 0 τ).Nonempty := nonempty_Ioo.2 hτ
  have lim : Tendsto g (𝓝[<] τ) (𝓝 l) := ga.antitoneOn.tendsto_nhdsWithin_Ioo_left ne bdd
  have l0 : 0 ≤ l := le_csInf (ne.image g) (by rintro _ ⟨r, hr, rfl⟩; exact (gp r hr).le)
  have ll : ∀ r ∈ Ioo 0 τ, l < g r := fun r hr => by
    obtain ⟨r', h1, h2⟩ := exists_between hr.2
    exact (csInf_le bdd ⟨r', ⟨hr.1.trans h1, h2⟩, rfl⟩).trans_lt (ga hr ⟨hr.1.trans h1, h2⟩ h1)
  have rc : Continuous fun x : ℝ => realPt (t.sign * x) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
  have fl : f (realPt (t.sign * l)) = c τ := by
    have h1 : Tendsto (fun r => f (realPt (t.sign * g r))) (𝓝[<] τ) (𝓝 (f (realPt (t.sign * l)))) :=
      (hf _ (cl _)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(rc.tendsto l).comp lim, Eventually.of_forall fun r => cl _⟩)
    have h2 : Tendsto c (𝓝[<] τ) (𝓝 (c τ)) := by
      have := (cc τ ⟨hτ.le, le_rfl⟩).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := τ))
      rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hτ] at this
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hτ] with r hr using (ge r hr).symm
  let G : ℝ → ℝ := fun r => if r < τ then g r else l
  have G1 : ∀ r, r < τ → G r = g r := fun r hr => ite_eq_left hr
  have G2 : G τ = l := ite_eq_right (lt_irrefl τ)
  have GG : ∀ r ∈ Ioc 0 τ, r = τ ∨ r ∈ Ioo 0 τ := fun r hr => hr.2.eq_or_lt.imp id fun h => ⟨hr.1, h⟩
  refine ⟨G, ?_, ?_, G2 ▸ l0, fun r hr => G1 r hr.2 ▸ gp r hr, ?_, ?_⟩
  · intro r hr
    rcases GG r hr with rfl | h
    · refine ContinuousWithinAt.mono (t := insert r (Iio r)) ?_ fun x hx => hx.2.eq_or_lt.imp id id
      rw [continuousWithinAt_insert_self]
      show Tendsto G (𝓝[<] r) (𝓝 (G r))
      rw [G2]
      exact lim.congr' (eventually_mem_nhdsWithin.mono fun x hx => (G1 x hx).symm)
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 := (gc r h).continuousAt (Ioo_mem_nhds h.1 h.2)
      refine h1.congr ?_
      filter_upwards [Iio_mem_nhds h.2] with x hx using (G1 x hx).symm
  · intro r hr r' hr' h
    have h1 : r < τ := h.trans_le hr'.2
    rw [G1 r h1]
    rcases GG r' hr' with rfl | h2
    · rw [G2]; exact ll r ⟨hr.1, h1⟩
    · rw [G1 r' h2.2]; exact ga ⟨hr.1, h1⟩ h2 h
  · intro r hr
    rcases GG r hr with rfl | h
    · rw [G2]; exact fl
    · rw [G1 r h.2]; exact ge r h
  · intro r hr m hm
    rcases GG r hr with rfl | h
    · rw [G2] at hm
      rcases hm.eq_or_lt with rfl | h1
      · exact ⟨r, ⟨hr.1, le_rfl⟩, G2⟩
      · obtain ⟨_, ⟨r', h2, rfl⟩, h3⟩ := exists_lt_of_csInf_lt (ne.image g) h1
        obtain ⟨r'', h4, h5⟩ := cov r' h2 m h3.le
        have h6 := h4.2.trans_lt h2.2
        exact ⟨r'', ⟨h4.1, h6.le⟩, (G1 _ h6).trans h5⟩
    · rw [G1 r h.2] at hm
      obtain ⟨r', h4, h5⟩ := cov r h m hm
      exact ⟨r', h4, (G1 _ (h4.2.trans_lt h.2)).trans h5⟩

end IGBlueprint.Lib.N11_4Srn
