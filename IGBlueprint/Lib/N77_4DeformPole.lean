import IGBlueprint.S29LiftsData
import IGBlueprint.Lib.N29_2B
import IGBlueprint.Lib.N17_2Window

/-! Node 77.4: a crossing pair does not pass through infinity. "Trace in the closure of the strip"
alone allows it, the lifted line taking the value `value pole = 0` there; the two `lower` clauses
forbid it, because a line which goes to infinity inside the strip has no far right points on the
closure of one of its sides.

The annular cut enters only through its three numbers (`Frame`), with the same words as in the
root file, so that this module imports no round data file. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N77_4

open IGBlueprint

/-- The three numbers of an annular cut which the planar argument uses. -/
structure Frame where
  modulus : ℝ
  driver : ℝ
  force : ℝ

namespace Frame

def oneEdge (I : Frame) := pt '' {z : ℂ | z.re = I.modulus}

def strip (I : Frame) := pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}

def start (I : Frame) (s : Bool) := pt ((if s then I.force else I.driver)*Complex.I)

def extendedLine (A : Curve) (I : Frame) : Passage :=
  ⟨univ,fun t => if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t)
    else value A.finish+(t-1 : ℝ), 0, I.modulus⟩

end Frame

/-- `Passage.translate`, unfolded. -/
def ptr (a : Passage) (i : ℤ) : Passage := {a with pos := deck i ∘ a.pos}

/-- `Passage.lower`, unfolded. -/
def plower (a b : Passage) : Prop :=
  a.below ⊆ b.below ∧ b.above ⊆ a.above ∧
    range a.pos ⊆ closure b.below ∧ range b.pos ⊆ closure a.above

/-- A set which contains every connected set of the complement of the line that it meets. -/
def Saturated (L T : Set ℂ) : Prop :=
  ∀ K, IsPreconnected K → K ⊆ Lᶜ → (K ∩ T).Nonempty → K ⊆ T

theorem saturated_upSet {f : ℝ → ℂ} : Saturated (range f) (upSet f) := by
  intro K hK hsub ⟨w, hwK, hw⟩ z hz
  refine hw.mono fun y hy => ?_
  have e1 := connectedComponentIn_eq (hK.subset_connectedComponentIn hwK hsub hz)
  rw [connectedComponentIn_eq hy, e1]
  exact mem_connectedComponentIn (hsub hz)

theorem saturated_downSet {f : ℝ → ℂ} : Saturated (range f) (downSet f) := by
  intro K hK hsub ⟨w, hwK, hw⟩ z hz
  refine hw.mono fun y hy => ?_
  have e1 := connectedComponentIn_eq (hK.subset_connectedComponentIn hwK hsub hz)
  rw [connectedComponentIn_eq hy, e1]
  exact mem_connectedComponentIn (hsub hz)

/-- A path from the base of the strip which leaves to `+ i∞` inside the strip: no point to the
right of the strip is in the closure of the upper side of a set containing it and the left ray. -/
theorem not_mem_closure_above {h m t₀ : ℝ} {u : ℝ → ℂ} (ht₀ : 0 < t₀)
    (hu : ContinuousOn u (Ico 0 t₀)) (hi : InjOn u (Ico 0 t₀)) (h0 : u 0 = (h : ℂ) * I)
    (hre : ∀ t ∈ Ico (0 : ℝ) t₀, (u t).re ∈ Icc 0 m)
    (hlim : Tendsto (fun t => (u t).im) (𝓝[<] t₀) atTop) {A : Set ℂ}
    (hray : ∀ s ≤ (0 : ℝ), (h : ℂ) * I + s ∈ A) (hA : u '' Ico 0 t₀ ⊆ A) {w : ℂ} (hw : m < w.re) :
    w ∉ closure {z : ℂ | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn Aᶜ (y * I)} := by
  set L : Set ℂ := (fun s : ℝ => (h : ℂ) * I + s) '' Iic 0 ∪ u '' Ico 0 t₀ with hL
  have hLA : L ⊆ A := union_subset (image_subset_iff.2 fun s hs => hray s hs) hA
  have i0 : (0 : ℝ) ∈ Ico 0 t₀ := ⟨le_rfl, ht₀⟩
  have hm : 0 ≤ m := by
    have := hre 0 i0
    rw [h0] at this
    simpa using this.2
  -- the image of `[0, t₀)` is closed
  have hLc : IsClosed L := by
    refine IsClosed.union ?_ ?_
    · have : (fun s : ℝ => (h : ℂ) * I + s) '' Iic 0 = {z : ℂ | z.im = h ∧ z.re ≤ 0} := by
        ext z
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨by simp, by simpa using hs⟩
        · rintro ⟨h1, h2⟩
          exact ⟨z.re, h2, Complex.ext (by simp) (by simp [h1])⟩
      rw [this]
      exact (isClosed_eq continuous_im continuous_const).inter
        (isClosed_le continuous_re continuous_const)
    · refine isClosed_of_closure_subset fun z hz => ?_
      have hev : ∀ᶠ t in 𝓝[<] t₀, |z.im| + 1 < (u t).im := hlim.eventually_gt_atTop _
      obtain ⟨t₁, ht₁, H⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht₀).1 hev
      set t₂ := max t₁ 0 with ht₂
      have ht₂' : t₂ < t₀ := max_lt ht₁ ht₀
      have hK : IsCompact (u '' Icc 0 t₂) :=
        isCompact_Icc.image_of_continuousOn (hu.mono (Icc_subset_Ico_right ht₂'))
      have hsub : u '' Ico 0 t₀ ∩ {z' : ℂ | z'.im < |z.im| + 1} ⊆ u '' Icc 0 t₂ := by
        rintro _ ⟨⟨t, ht, rfl⟩, him⟩
        refine ⟨t, ⟨ht.1, not_lt.1 fun c => ?_⟩, rfl⟩
        have : |z.im| + 1 < (u t).im := H ⟨(le_max_left _ _).trans_lt c, ht.2⟩
        exact lt_irrefl _ (this.trans him)
      have hzn : z ∈ {z' : ℂ | z'.im < |z.im| + 1} := by
        show z.im < |z.im| + 1
        linarith [le_abs_self z.im]
      have : z ∈ closure (u '' Ico 0 t₀ ∩ {z' : ℂ | z'.im < |z.im| + 1}) := by
        rw [inter_comm]
        exact (isOpen_lt continuous_im continuous_const).inter_closure ⟨hzn, hz⟩
      have := closure_mono hsub this
      rw [hK.isClosed.closure_eq] at this
      exact image_mono (Icc_subset_Ico_right ht₂') this
  intro hcl
  obtain ⟨w', hw'm, hw'⟩ := mem_closure_iff.1 hcl {z : ℂ | m < z.re}
    (isOpen_lt continuous_const continuous_re) hw
  obtain ⟨y, hy, hyh⟩ := (hw'.and (eventually_gt_atTop (max h 0))).exists
  have hyh' : h < y := (le_max_left _ _).trans_lt hyh
  have hy0 : 0 < y := (le_max_right _ _).trans_lt hyh
  -- a path from `w'` to `y i` off `L`
  have hyA : (y : ℂ) * I ∈ Aᶜ := connectedComponentIn_nonempty_iff.1 ⟨w', hy⟩
  have hyL : (y : ℂ) * I ∈ Lᶜ := compl_subset_compl.2 hLA hyA
  have hw'L : w' ∈ connectedComponentIn Lᶜ ((y : ℂ) * I) :=
    connectedComponentIn_mono _ (compl_subset_compl.2 hLA) hy
  have hpc : IsPathConnected (connectedComponentIn Lᶜ ((y : ℂ) * I)) :=
    (hLc.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hyL)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn w' hw'L _ (mem_connectedComponentIn hyL)
  set K : Set ℂ := range γ with hKd
  have hKc : IsCompact K := isCompact_range γ.continuous
  have hKL : K ⊆ Lᶜ := by
    rintro _ ⟨s, rfl⟩
    exact connectedComponentIn_subset _ _ (hγ s)
  have hw'K : w' ∈ K := ⟨0, γ.source⟩
  have hyK : (y : ℂ) * I ∈ K := ⟨1, γ.target⟩
  obtain ⟨M, hM⟩ := (hKc.image continuous_im.norm).bddAbove
  have hMK : ∀ z ∈ K, |z.im| ≤ M := fun z hz => hM ⟨z, hz, rfl⟩
  set H := max (max M y) (max h |w'.im|) + 1 with hH
  have hHM : M < H := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hHy : y < H := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hHh : h < H := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (lt_add_one _)
  have hHw : |w'.im| < H :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (lt_add_one _)
  -- the first time at height `H`
  obtain ⟨s, hs, hsH⟩ : ∃ s ∈ Ico (0 : ℝ) t₀, H ≤ (u s).im := by
    have h1 : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico (0 : ℝ) t₀ := by
      refine mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds ht₀)) fun t ht => ?_
      exact ⟨le_of_lt ht.2, ht.1⟩
    obtain ⟨t, h2, h3⟩ := ((hlim.eventually_ge_atTop H).and h1).exists
    exact ⟨t, h3, h2⟩
  have hsI : Icc 0 s ⊆ Ico 0 t₀ := Icc_subset_Ico_right hs.2
  set S := Icc 0 s ∩ (fun t => (u t).im) ⁻¹' Ici H with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((continuous_im.comp_continuousOn (hu.mono hsI)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) inter_subset_left
  obtain ⟨t₁, ht₁, hmin⟩ := hSc.exists_isLeast ⟨s, ⟨hs.1, le_rfl⟩, hsH⟩
  have ht₁0 : 0 ≤ t₁ := ht₁.1.1
  have ht₁I : Icc 0 t₁ ⊆ Ico 0 t₀ := (Icc_subset_Icc le_rfl ht₁.1.2).trans hsI
  have hu0 : (u 0).im = h := by rw [h0]; simp
  have before : ∀ t ∈ Ico 0 t₁, (u t).im < H := fun t ht => not_le.1 fun c =>
    ht.2.not_ge (hmin ⟨⟨ht.1, ht.2.le.trans ht₁.1.2⟩, c⟩)
  have at₁ : (u t₁).im = H := by
    refine le_antisymm (not_lt.1 fun c => ?_) ht₁.2
    obtain ⟨t, ht, e⟩ := intermediate_value_Ico ht₁0
      (continuous_im.comp_continuousOn (hu.mono ht₁I))
      (show H ∈ Ico ((u 0).im) ((u t₁).im) from ⟨by rw [hu0]; exact hHh.le, c⟩)
    exact (before t ht).ne e
  -- the proper line which turns right at height `H`
  set f : ℝ → ℂ := fun t =>
    u (max 0 (min t₁ t)) + ((min t 0 + max (t - t₁) 0 : ℝ) : ℂ) with hf
  have fl : ∀ t ≤ (0 : ℝ), f t = (h : ℂ) * I + t := by
    intro t ht
    simp only [hf]
    rw [min_eq_right (ht.trans ht₁0), max_eq_left ht, min_eq_left ht,
      max_eq_right (by linarith), add_zero, h0]
  have fm : ∀ t ∈ Icc 0 t₁, f t = u t := by
    intro t ht
    simp only [hf]
    rw [min_eq_right ht.2, max_eq_right ht.1, min_eq_right ht.1,
      max_eq_right (by linarith [ht.2] : t - t₁ ≤ 0), add_zero, ofReal_zero, add_zero]
  have fr : ∀ t, t₁ ≤ t → f t = u t₁ + ((t - t₁ : ℝ) : ℂ) := by
    intro t ht
    simp only [hf]
    rw [min_eq_left ht, max_eq_right ht₁0, min_eq_right (ht₁0.trans ht),
      max_eq_left (by linarith : (0 : ℝ) ≤ t - t₁), zero_add]
  have re_l : ∀ t ≤ (0 : ℝ), (f t).re = t := fun t ht => by rw [fl t ht]; simp
  have re_r : ∀ t, t₁ ≤ t → (f t).re = (u t₁).re + (t - t₁) := fun t ht => by
    rw [fr t ht, add_re, ofReal_re]
  have it₁ : t₁ ∈ Icc 0 t₁ := right_mem_Icc.2 ht₁0
  have hfP : ProperLine f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun t => ht₁I ⟨le_max_left _ _, max_le ht₁0 (min_le_left _ _)⟩).add ?_
      exact continuous_ofReal.comp ((continuous_id.min continuous_const).add
        ((continuous_id.sub continuous_const).max continuous_const))
    · have key : ∀ a b, a ≤ b → f a = f b → a = b := by
        intro a b hab e
        have er := congrArg Complex.re e
        have ei := congrArg Complex.im e
        rcases le_or_gt b 0 with b0 | b0
        · rwa [re_l a (hab.trans b0), re_l b b0] at er
        rcases le_or_gt t₁ a with a1 | a1
        · rw [re_r a a1, re_r b (a1.trans hab)] at er
          linarith
        rcases le_or_gt a 0 with a0 | a0
        · rw [re_l a a0] at er
          rw [fl a a0] at ei
          simp at ei
          rcases le_or_gt b t₁ with b1 | b1
          · have hbI : b ∈ Icc 0 t₁ := ⟨b0.le, b1⟩
            rw [fm b hbI] at er ei e
            have a00 : a = 0 := le_antisymm a0 (er ▸ (hre b (ht₁I hbI)).1)
            rw [a00] at e
            rw [fm 0 (left_mem_Icc.2 ht₁0)] at e
            exact absurd (hi i0 (ht₁I hbI) e) b0.ne
          · rw [fr b b1.le, add_im, ofReal_im, add_zero, at₁] at ei
            exact absurd ei hHh.ne
        have haI : a ∈ Icc 0 t₁ := ⟨a0.le, a1.le⟩
        rcases le_or_gt b t₁ with b1 | b1
        · have hbI : b ∈ Icc 0 t₁ := ⟨b0.le, b1⟩
          rw [fm a haI, fm b hbI] at e
          exact hi (ht₁I haI) (ht₁I hbI) e
        · have ei := congrArg Complex.im ((fm a haI).symm.trans (e.trans (fr b b1.le)))
          rw [add_im, ofReal_im, add_zero, at₁] at ei
          exact absurd ei (before a ⟨a0.le, a1⟩).ne
      intro a b e
      rcases le_total a b with c | c
      · exact key a b c e
      · exact (key b a c e.symm).symm
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact (re_l t ht).symm
    · have : Tendsto (fun t : ℝ => (u t₁).re + (t - t₁)) atTop atTop :=
        tendsto_atTop_add_const_left _ _
          (tendsto_atTop_add_const_right _ (-t₁) tendsto_id)
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop t₁] with t ht
      exact (re_r t ht).symm
  have hrange : ∀ z ∈ range f, z ∈ L ∨ (z.im = H ∧ (u t₁).re ≤ z.re) := by
    rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with t0 | t0
    · exact Or.inl (Or.inl ⟨t, t0, (fl t t0).symm⟩)
    rcases le_or_gt t t₁ with t1 | t1
    · exact Or.inl (Or.inr ⟨t, ht₁I ⟨t0.le, t1⟩, (fm t ⟨t0.le, t1⟩).symm⟩)
    · refine Or.inr ⟨by rw [fr t t1.le, add_im, ofReal_im, add_zero, at₁], ?_⟩
      rw [re_r t t1.le]
      linarith
  have hKf : K ⊆ (range f)ᶜ := by
    intro z hz hzf
    rcases hrange z hzf with h1 | ⟨h1, -⟩
    · exact hKL hz h1
    · have := (le_abs_self z.im).trans (hMK z hz)
      linarith
  have re1 := (hre t₁ (ht₁I it₁))
  have hdown : w' ∈ downSet f := by
    refine hfP.mem_downSet_of_ray fun t ht hmem => ?_
    have r1 : (w' - (t : ℂ) * I).re = w'.re := by simp
    have i1 : (w' - (t : ℂ) * I).im = w'.im - t := by simp
    have hr : m < w'.re := hw'm
    rcases hrange _ hmem with (⟨s', hs', e⟩ | ⟨s', hs', e⟩) | ⟨h1, -⟩
    · have er := congrArg Complex.re e
      rw [r1] at er
      simp at er
      linarith [show s' ≤ 0 from hs']
    · have := (hre s' hs').2
      rw [e, r1] at this
      linarith
    · rw [i1] at h1
      linarith [le_abs_self w'.im]
  have hup : (y : ℂ) * I ∈ upSet f := by
    set z' : ℂ := (y : ℂ) * I - 1 with hz'
    have hz'u : z' ∈ upSet f := by
      refine hfP.mem_upSet_of_ray fun t ht hmem => ?_
      have r1 : (z' + (t : ℂ) * I).re = -1 := by simp [hz']
      have i1 : (z' + (t : ℂ) * I).im = y + t := by simp [hz']
      rcases hrange _ hmem with (⟨s', hs', e⟩ | ⟨s', hs', e⟩) | ⟨-, h2⟩
      · have ei := congrArg Complex.im e
        rw [i1] at ei
        simp at ei
        linarith
      · have := (hre s' hs').1
        rw [e, r1] at this
        linarith
      · rw [r1] at h2
        linarith [re1.1]
    refine saturated_upSet (segment ℝ z' ((y : ℂ) * I)) (convex_segment _ _).isPreconnected ?_
      ⟨z', left_mem_segment _ _ _, hz'u⟩ (right_mem_segment _ _ _)
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ hmem
    have zr : (a • z' + b • ((y : ℂ) * I)).re = -a := by simp [hz']
    have zi : (a • z' + b • ((y : ℂ) * I)).im = y := by
      simp [hz']
      rw [← add_mul, hab, one_mul]
    rcases hrange _ hmem with (⟨s', hs', e⟩ | ⟨s', hs', e⟩) | ⟨h1, -⟩
    · have ei := congrArg Complex.im e
      rw [zi] at ei
      simp at ei
      linarith
    · have hr := (hre s' hs').1
      rw [e, zr] at hr
      have a0 : a = 0 := by linarith
      have b1 : b = 1 := by linarith
      rw [a0, b1, zero_smul, zero_add, one_smul] at e
      exact hyL (Or.inr ⟨s', hs', e⟩)
    · rw [zi] at h1
      linarith
  have := saturated_downSet K (isPreconnected_range γ.continuous) hKf ⟨w', hw'K, hdown⟩ hyK
  exact Set.disjoint_left.1 hfP.sides.2.2.1 hup this

/-- The same for a path which leaves to `- i∞` and the lower side. -/
theorem not_mem_closure_below {h m t₀ : ℝ} {u : ℝ → ℂ} (ht₀ : 0 < t₀)
    (hu : ContinuousOn u (Ico 0 t₀)) (hi : InjOn u (Ico 0 t₀)) (h0 : u 0 = (h : ℂ) * I)
    (hre : ∀ t ∈ Ico (0 : ℝ) t₀, (u t).re ∈ Icc 0 m)
    (hlim : Tendsto (fun t => (u t).im) (𝓝[<] t₀) atBot) {A : Set ℂ}
    (hray : ∀ s ≤ (0 : ℝ), (h : ℂ) * I + s ∈ A) (hA : u '' Ico 0 t₀ ⊆ A) {w : ℂ} (hw : m < w.re) :
    w ∉ closure {z : ℂ | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn Aᶜ (y * I)} := by
  intro hcl
  set c : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph with hc
  have cv : ∀ z, c z = (starRingEnd ℂ) z := fun z => rfl
  have cc : ∀ z, c (c z) = z := fun z => Complex.conj_conj z
  refine not_mem_closure_above (h := -h) (m := m) (u := fun t => c (u t)) (A := c '' A)
    (w := c w) ht₀ (c.continuous.comp_continuousOn hu) (c.injective.comp_injOn hi) ?_ ?_ ?_ ?_ ?_
    (by simpa [cv] using hw) ?_
  · rw [h0, cv]
    simp
  · intro t ht
    simpa [cv] using hre t ht
  · refine (tendsto_neg_atBot_atTop.comp hlim).congr fun t => ?_
    simp [cv]
  · intro s hs
    refine ⟨_, hray s hs, ?_⟩
    simp [cv]
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hA ⟨t, ht, rfl⟩, rfl⟩
  · have key : ∀ z, (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn Aᶜ (y * I)) →
        ∀ᶠ y : ℝ in atTop, c z ∈ connectedComponentIn (c '' A)ᶜ (y * I) := by
      intro z hz
      filter_upwards [tendsto_neg_atTop_atBot.eventually hz] with y hy
      have hne : ((-y : ℝ) : ℂ) * I ∈ Aᶜ := connectedComponentIn_nonempty_iff.1 ⟨z, hy⟩
      have e : c (((-y : ℝ) : ℂ) * I) = (y : ℂ) * I := by
        rw [cv]
        simp
      have := c.image_connectedComponentIn hne
      rw [e, c.image_compl] at this
      rw [← this]
      exact ⟨z, hy, rfl⟩
    exact map_mem_closure c.continuous hcl fun z hz => key z hz

/-- A crossing path through infinity has one side with no far right points. -/
theorem escape {m h : ℝ} {X : Curve} (hX : X.Simple) (hs : X.start = pt ((h : ℂ) * I))
    (htr : X.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m})) (hp : pole ∈ X.trace) {A : Set ℂ}
    (hray : ∀ s ≤ (0 : ℝ), (h : ℂ) * I + s ∈ A)
    (hA : ∀ t ∈ unitInterval, value (X.run t) ∈ A) :
    (∀ w : ℂ, m < w.re →
        w ∉ closure {z : ℂ | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn Aᶜ (y * I)}) ∨
      (∀ w : ℂ, m < w.re →
        w ∉ closure {z : ℂ | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn Aᶜ (y * I)}) := by
  have hc : Continuous X.run := N17_2Window.continuous_run X
  have hs' : X.run 0 = pt ((h : ℂ) * I) := hs
  -- the first time at `pole`
  set S := unitInterval ∩ X.run ⁻¹' {pole} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨t₀, ht₀, hmin⟩ := hSc.exists_isLeast (by
    obtain ⟨t, ht, e⟩ := hp
    exact ⟨t, ht, e⟩)
  have ht₀p : X.run t₀ = pole := ht₀.2
  have h0p : X.run 0 ≠ pole := by rw [hs']; exact OnePoint.coe_ne_infty _
  have ht₀0 : 0 < t₀ := lt_of_le_of_ne ht₀.1.1 fun e => h0p (e ▸ ht₀p)
  have hI : Ico 0 t₀ ⊆ unitInterval := fun t ht => ⟨ht.1, ht.2.le.trans ht₀.1.2⟩
  have hfin : ∀ t ∈ Ico (0 : ℝ) t₀, X.run t = pt (value (X.run t)) := by
    intro t ht
    have : X.run t ≠ pole := fun c => ht.2.not_ge (hmin ⟨hI ht, c⟩)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 this
    rw [← hz]
    rfl
  set u : ℝ → ℂ := fun t => value (X.run t) with hu
  have huc : ContinuousOn u (Ico 0 t₀) := by
    intro t ht
    have hv : ContinuousAt value (X.run t) := by
      rw [hfin t ht]
      exact OnePoint.continuousAt_coe.2 (continuousAt_id.congr (Eventually.of_forall fun _ => rfl))
    exact (hv.comp hc.continuousAt).continuousWithinAt
  have hui : InjOn u (Ico 0 t₀) := by
    intro a ha b hb e
    refine hX (hI ha) (hI hb) ?_
    rw [hfin a ha, hfin b hb]
    exact congrArg pt e
  have hu0 : u 0 = (h : ℂ) * I := by
    show value (X.run 0) = _
    rw [hs']
    rfl
  have hre : ∀ t ∈ Ico (0 : ℝ) t₀, (u t).re ∈ Icc 0 m := by
    intro t ht
    have h1 : pt (u t) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) := by
      rw [← hfin t ht]
      exact htr ⟨t, hI ht, rfl⟩
    have h2 : u t ∈ closure {z : ℂ | z.re ∈ Ioo 0 m} := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h1
    exact closure_minimal (t := {z : ℂ | z.re ∈ Icc 0 m})
      (fun z hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage continuous_re) h2
  -- the height tends to infinity
  have hbig : ∀ R : ℝ, ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico (0 : ℝ) t₀ ∧ R < |(u t).im| := by
    intro R
    have hK : IsCompact (closedBall (0 : ℂ) (R + m)) := isCompact_closedBall _ _
    have hnb : (pt '' closedBall (0 : ℂ) (R + m))ᶜ ∈ 𝓝 (X.run t₀) := by
      rw [ht₀p]
      refine (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨z, -, e⟩
      exact OnePoint.coe_ne_infty z e
    have h1 : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico (0 : ℝ) t₀ := by
      refine mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds ht₀0)) fun t ht => ?_
      exact ⟨le_of_lt ht.2, ht.1⟩
    filter_upwards [h1, nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds hnb)] with t ht h2
    refine ⟨ht, not_le.1 fun c => h2 ⟨u t, ?_, (hfin t ht).symm⟩⟩
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have := hre t ht
    rw [abs_of_nonneg this.1]
    linarith [this.2]
  obtain ⟨t₁, ht₁, H⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht₀0).1 (hbig 1)
  have hK : Ioo (max t₁ 0) t₀ ⊆ Ico 0 t₀ := fun t ht =>
    ⟨((le_max_right _ _).trans_lt ht.1).le, ht.2⟩
  have hJ : ∀ t ∈ Ioo (max t₁ 0) t₀, 1 < |(u t).im| := fun t ht =>
    (H ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩).2
  have hmax : max t₁ 0 < t₀ := max_lt ht₁ ht₀0
  have hev : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ioo (max t₁ 0) t₀ := Ioo_mem_nhdsLT hmax
  have hsign : (∀ t ∈ Ioo (max t₁ 0) t₀, 0 < (u t).im) ∨
      (∀ t ∈ Ioo (max t₁ 0) t₀, (u t).im < 0) := by
    by_contra hc'
    rw [not_or] at hc'
    push Not at hc'
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hc'
    have h0mem : (0 : ℝ) ∈ (fun t => (u t).im) '' Ioo (max t₁ 0) t₀ :=
      (isPreconnected_Ioo.image _ (continuous_im.comp_continuousOn
        (huc.mono hK))).Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨ha', hb'⟩
    obtain ⟨t, ht, e⟩ := h0mem
    have e' : (u t).im = 0 := e
    have := hJ t ht
    rw [e', abs_zero] at this
    linarith
  have hAu : u '' Ico 0 t₀ ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact hA t (hI ht)
  have habs : Tendsto (fun t => |(u t).im|) (𝓝[<] t₀) atTop :=
    tendsto_atTop.2 fun R => (hbig R).mono fun t ht => ht.2.le
  rcases hsign with hpos | hneg
  · refine Or.inl fun w hw => not_mem_closure_above ht₀0 huc hui hu0 hre ?_ hray hAu hw
    refine habs.congr' ?_
    filter_upwards [hev] with t ht
    exact abs_of_pos (hpos t ht)
  · refine Or.inr fun w hw => not_mem_closure_below ht₀0 huc hui hu0 hre ?_ hray hAu hw
    refine tendsto_neg_atTop_iff.1 (habs.congr' ?_)
    filter_upwards [hev] with t ht
    exact abs_of_neg (hneg t ht)

/-- A crossing pair with the two `lower` clauses does not pass through infinity. -/
theorem no_pole (I : Frame) (X Y : Curve)
    (hX : X.Simple ∧ X.start = I.start false ∧ X.finish ∈ I.oneEdge ∧ X.trace ⊆ closure I.strip)
    (hY : Y.Simple ∧ Y.start = I.start true ∧ Y.finish ∈ I.oneEdge ∧ Y.trace ⊆ closure I.strip)
    (hl : ∀ j : ℤ, let C := ptr (I.extendedLine X) j
      let D := ptr (I.extendedLine Y) j
      plower C D ∧ plower D (ptr (I.extendedLine X) (j + 1))) :
    pole ∉ X.trace ∧ pole ∉ Y.trace := by
  set a := I.extendedLine X with ha
  set b := I.extendedLine Y with hb
  -- far right points of every translate
  have far : ∀ (Z : Curve), Z.finish ∈ I.oneEdge → ∀ j : ℤ,
      ∃ w ∈ range (ptr (I.extendedLine Z) j).pos, I.modulus < w.re := by
    intro Z hZ j
    obtain ⟨z, hz, e⟩ := hZ
    refine ⟨_, ⟨2, rfl⟩, ?_⟩
    have h2 : (I.extendedLine Z).pos 2 = value Z.finish + ((2 - 1 : ℝ) : ℂ) := by
      show (if (2 : ℝ) < 0 then _ else if (2 : ℝ) ≤ 1 then _ else _) = _
      rw [if_neg (by norm_num), if_neg (by norm_num)]
    have hv : value Z.finish = z := by rw [← e]; rfl
    show I.modulus < (deck j ((I.extendedLine Z).pos 2)).re
    have hzr : z.re = I.modulus := hz
    rw [h2, hv]
    simp [deck, hzr]
  have mem : ∀ (Z : Curve), ∀ t ∈ unitInterval, value (Z.run t) ∈ range (I.extendedLine Z).pos := by
    intro Z t ht
    refine ⟨t, ?_⟩
    show (if t < 0 then _ else if t ≤ 1 then _ else _) = _
    rw [if_neg ht.1.not_gt, if_pos ht.2]
  have ray : ∀ (Z : Curve) (h : ℝ), Z.start = pt ((h : ℂ) * Complex.I) →
      ∀ s ≤ (0 : ℝ), (h : ℂ) * Complex.I + s ∈ range (I.extendedLine Z).pos := by
    intro Z h hZ s hs
    have hv : value Z.start = (h : ℂ) * Complex.I := by rw [hZ]; rfl
    rcases hs.eq_or_lt with h0 | h0
    · have : value (Z.run 0) = (h : ℂ) * Complex.I := hv
      rw [h0, ofReal_zero, add_zero, ← this]
      exact mem Z 0 ⟨le_rfl, zero_le_one⟩
    · refine ⟨s, ?_⟩
      show (if s < 0 then _ else if s ≤ 1 then _ else _) = _
      rw [if_pos h0, hv]
  have z0 : ∀ c : Passage, (ptr c 0).pos = c.pos := by
    intro c
    funext t
    show deck 0 (c.pos t) = c.pos t
    simp [deck]
  have above0 : ∀ c : Passage, (ptr c 0).above =
      {z : ℂ | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range c.pos)ᶜ (y * Complex.I)} := by
    intro c
    show {z : ℂ | ∀ᶠ y : ℝ in atTop,
      z ∈ connectedComponentIn (range (ptr c 0).pos)ᶜ (y * Complex.I)} = _
    rw [z0]
  have below0 : ∀ c : Passage, (ptr c 0).below =
      {z : ℂ | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range c.pos)ᶜ (y * Complex.I)} := by
    intro c
    show {z : ℂ | ∀ᶠ y : ℝ in atBot,
      z ∈ connectedComponentIn (range (ptr c 0).pos)ᶜ (y * Complex.I)} = _
    rw [z0]
  constructor
  · intro hp
    rcases escape (m := I.modulus) (h := I.driver) (A := range a.pos) hX.1 hX.2.1 hX.2.2.2 hp
      (ray X _ hX.2.1) (mem X) with H | H
    · obtain ⟨w, hw, hwm⟩ := far Y hY.2.2.1 0
      have := (hl 0).1.2.2.2 hw
      rw [above0] at this
      exact H w hwm this
    · obtain ⟨w, hw, hwm⟩ := far Y hY.2.2.1 (-1)
      have l := (hl (-1)).2
      rw [show (-1 : ℤ) + 1 = 0 from rfl] at l
      have := l.2.2.1 hw
      rw [below0] at this
      exact H w hwm this
  · intro hp
    rcases escape (m := I.modulus) (h := I.force) (A := range b.pos) hY.1 hY.2.1 hY.2.2.2 hp
      (ray Y _ hY.2.1) (mem Y) with H | H
    · obtain ⟨w, hw, hwm⟩ := far X hX.2.2.1 (0 + 1)
      have := (hl 0).2.2.2.2 hw
      rw [above0] at this
      exact H w hwm this
    · obtain ⟨w, hw, hwm⟩ := far X hX.2.2.1 0
      have := (hl 0).1.2.2.1 hw
      rw [below0] at this
      exact H w hwm this

end IGBlueprint.Lib.N77_4
