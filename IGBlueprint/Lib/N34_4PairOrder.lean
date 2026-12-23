import IGBlueprint.Lib.N27_5Final
import IGBlueprint.Lib.N27_5FinGateB
import IGBlueprint.Lib.N28_4FinFresh
import IGBlueprint.Lib.N28_4FinRule
import IGBlueprint.Lib.N32_1FinDefs
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.N34_4PairSector
import IGBlueprint.Lib.N28_2P5Nest
import IGBlueprint.Lib.N28_2FinCast
import IGBlueprint.S36Incident

/-! 34.4: contacts of two plane rays near a point which neither has visited
before happen in the same order on both.

Where the rays already run together there, both follow one curve. Elsewhere
two helper rays read them near the contact, one gate of 27.3 carries the
helpers, and the contacts of the two lines of a gate keep one order. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_5
open IGBlueprint.Lib.N28_2Fin (ratC)
open IGBlueprint.Lib.N28_2P5 (Kn)

/-- Contacts near `(s,t)` happen in the same order on both. -/
def LocalOrder (a b : Passage) (s t : ℝ) : Prop :=
  ∃ N ∈ 𝓝 s, ∃ M ∈ 𝓝 t, ∀ x ∈ N, ∀ x' ∈ N, ∀ y ∈ M, ∀ y' ∈ M,
    a.pos x = b.pos y → a.pos x' = b.pos y' → (x < x' ↔ y < y')

/-- The order of contacts where the two do not arrive together. -/
def OrderRule (a b : Passage) (s t : ℝ) : Prop := ¬ a.sameIn b s t → LocalOrder a b s t

/-- One trial: the order near `(s,t)` is that of two gate lines. -/
theorem order_of_trial {k : ℝ} (hk : flowing k) {V : Window} (H : Fld V)
    {a b u v : Passage} {s t : ℝ} {N M : Set ℝ} (hfr : a.freshAt b s t)
    (hnear : ∀ l r m n T' s' t', N27_3.ClearPair V u v l r m n → s' ∈ Ioo l T' → T' < r →
      t' ∈ Ioo m n → u.firstAt v T' s' t' → ∀ d' ∈ Ioo l s',
      NearPacket k (fun g => {h | N27_5Fin.GateFacts k g h ∧ N27_3.BoundedGap k g h})
        H u v l r m n T' s' t' d')
    (htr : TrialPair k V a b u v s t N M) : LocalOrder a b s t := by
  obtain ⟨l, r, m, n, T', S, W, s₀, t₀, hcl, ⟨hS, hau, -⟩, ⟨hW, hbv, -⟩,
    -, hTr, htW, hs₀, ht₀, hfirst, -⟩ := htr
  have hSr : S ∈ Icc l r := Ioo_subset_Icc_self hS
  obtain ⟨d', hd'l, hd'⟩ := exists_between (lt_min hs₀.1 hS.1)
  have hd's : d' < s₀ := hd'.trans_le (min_le_left _ _)
  have hd'S : d' < S := hd'.trans_le (min_le_right _ _)
  obtain ⟨g, H', C, e, f, j, u₁, v₁, -, ⟨hfacts, hgap⟩, hC, -, hu₁, hv₁, hfu, hfv,
    hor⟩ := hnear l r m n T' s₀ t₀ hcl hs₀ hTr ht₀ hfirst d' ⟨hd'l, hd's⟩
  have hSu : S ∈ Ioo u₁ r := ⟨hu₁.2.trans hd'S, hS.2⟩
  have hWv : W ∈ Ioo v₁ n := ⟨hv₁.2.trans_le htW, hW.2⟩
  have hbound := gap_bounds hk (hgap e (f T') (f s₀) (j t₀) hor)
  have horder := hfacts.order e hor.1 hbound.1
  obtain ⟨gs⟩ := Germ.nonempty hk hau hfr.1.1 (hcl.1.1.2.2 S hSr).1
  obtain ⟨gt⟩ := Germ.nonempty hk hbv hfr.2.1.1 (hcl.2.1.1.2.2 W (Ioo_subset_Icc_self hW)).1
  have hN' : ∀ᶠ x in 𝓝 s, gs.J ∈ 𝓝 x ∧ gs.φ x ∈ Ioo u₁ r := by
    refine (eventually_mem_nhds_iff.2 gs.hJ).and ?_
    refine (gs.continuousAt_φ gs.hJ).preimage_mem_nhds ?_
    rw [gs.φs]
    exact Ioo_mem_nhds hSu.1 hSu.2
  have hM' : ∀ᶠ y in 𝓝 t, gt.J ∈ 𝓝 y ∧ gt.φ y ∈ Ioo v₁ n := by
    refine (eventually_mem_nhds_iff.2 gt.hJ).and ?_
    refine (gt.continuousAt_φ gt.hJ).preimage_mem_nhds ?_
    rw [gt.φs]
    exact Ioo_mem_nhds hWv.1 hWv.2
  have contact : ∀ x y, gs.J ∈ 𝓝 x → gs.φ x ∈ Ioo u₁ r → gt.J ∈ 𝓝 y → gt.φ y ∈ Ioo v₁ n →
      a.pos x = b.pos y →
      (f (gs.φ x), j (gt.φ y)) ∈ (g.first k H').gateContacts (g.second k H') := by
    intro x y hx hxI hy hyI hp
    have h1 := carries_read (hfu.2.2 _ hxI) (germ_read hk gs hx)
    have h2 := carries_read (hfv.2.2 _ hyI) (germ_read hk gt hy)
    exact ⟨h1.1, h2.1, carries_meet hC h1 h2 hp⟩
  refine ⟨_, hN', _, hM', ?_⟩
  intro x hx x' hx' y hy y' hy' hp hp'
  have h1 := contact x y hx.1 hx.2 hy.1 hy.2 hp
  have h2 := contact x' y' hx'.1 hx'.2 hy'.1 hy'.2 hp'
  have h3 := horder _ h2 _ h1
  have hx1 : x < x' ↔ f (gs.φ x) < f (gs.φ x') := by
    rw [hfu.1.lt_iff_lt hx.2 hx'.2,
      gs.sφ.lt_iff_lt (mem_of_mem_nhds hx.1) (mem_of_mem_nhds hx'.1)]
  have hy1 : y < y' ↔ j (gt.φ y) < j (gt.φ y') := by
    rw [hfv.1.lt_iff_lt hy.2 hy'.2,
      gt.sφ.lt_iff_lt (mem_of_mem_nhds hy.1) (mem_of_mem_nhds hy'.1)]
  rw [hx1, hy1, ← not_le, ← not_le]
  exact not_congr h3

/-- The order of contacts for the two ordinary helper rays over a disk. -/
theorem diskOrder {k : ℝ} (hk : flowing k) (hB : Banks k) (hs : ShortHelpers k)
    (hjn : JointNear k) {X : Type} [MeasurableSpace X] (μ : Measure X) (U D : Window)
    (h : X → Fld U) (z : Fin 2 × ℕ → ℂ) (θ : Fin 2 → ℝ) (γ : X → Fin 2 × ℕ → Ray)
    (hU : Disk U) (hD : Disk D) (hDU : insideCompactly D U)
    (hf : OrdinaryFamily (Background.proper U (fun _ => 0)) k μ z (fun i => θ i.1) h γ)
    (hd : ∀ i : Fin 2, denseList U (fun n : ℕ => z (i,n+1))) :
    ∀ᵐ x ∂μ, let a := Passage.ray U (z (0,0)) (γ x (0,0)) k (θ 0)
      let b := Passage.ray U (z (1,0)) (γ x (1,0)) k (θ 1)
      ∀ s t, a.freshAt b s t → a.pos s ∈ points D → OrderRule a b s t := by
  have hDU'' : D ≤ U := fun w hw => hDU.2 (subset_closure hw)
  obtain ⟨Vs, hV, hs'⟩ := nearSelection hk hB hs μ U D h z θ γ hU hD hDU hf hd
  have hE : Typical k (fun g => {h | N27_5Fin.GateFacts k g h ∧ N27_3.BoundedGap k g h}) := by
    intro g hgv
    filter_upwards [N27_5Fin.ae_gateFacts hk hgv, N27_3.strictBounds hk g hgv] with y h1 h2
    exact ⟨h1, h2⟩
  have h4 : ∀ᵐ x ∂μ, ∀ p q : ℕ,
      let u := Passage.ray U (z (0,p)) (γ x (0,p)) k (θ 0)
      let v := Passage.ray U (z (1,q)) (γ x (1,q)) k (θ 1)
      ∀ i l r m n T' s t, N27_3.ClearPair (Vs i) u v l r m n → s ∈ Ioo l T' → T' < r →
        t ∈ Ioo m n → u.firstAt v T' s t → ∀ d' ∈ Ioo l s,
        NearPacket k (fun g => {h | N27_5Fin.GateFacts k g h ∧ N27_3.BoundedGap k g h})
          (restrictField (Vs i) (h x)) u v l r m n T' s t d' := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    have hfinj : Function.Injective (fun i : Fin 2 => (i, ![p,q] i)) :=
      fun _ _ e => (Prod.mk.inj e).1
    have hF := family_select hf (fun i : Fin 2 => (i, ![p,q] i)) hfinj
    have hjoint := ae_all_iff.2 fun i : ℕ =>
      hjn (Background.proper U (fun _ => 0)) μ _ _ h _ hF _ hE (Vs i)
        ((hV i).1.trans hDU'') (hV i).2.1 (hV i).2.2
    filter_upwards [hjoint] with x hy
    exact fun i => hy i
  filter_upwards [h4, hs'] with x hy hz
  intro a b s t hfr hpos hns
  obtain ⟨p, q, i, htr⟩ := hz s t hfr hpos hns univ univ_mem univ univ_mem
  exact order_of_trial hk (restrictField (Vs i) (h x)) hfr (hy p q i) htr

/-- The order rule for every ordered pair of helper rays of the ensemble. -/
def ReadOrder (k : ℝ) (D U : Window) (z : List2) (θ : Fin 2 → ℝ) (y : Draw) : Prop :=
  ∀ j n j' n' : ℕ, let u := auxRay k U z θ y (0,j,n)
    let v := auxRay k U z θ y (1,j',n')
    ∀ s t, u.freshAt v s t → u.pos s ∈ points D → OrderRule u v s t

theorem allOrders {k : ℝ} (hk : flowing k) (hB : Banks k) (hs : ShortHelpers k)
    (hjn : JointNear k) {D U : Window}
    (hD : Disk D) (hU : Disk U) (hDU : insideCompactly D U)
    {z : List2} (hz : ∀ i, denseList U (z i)) {θ : Fin 2 → ℝ}
    {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) :
    ∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, ReadOrder k D U z θ y := by
  obtain ⟨hf, hQ, hμ, -⟩ := he
  have hprob : IsProbabilityMeasure μ := hf.2.2.1
  have hsf : SFinite (diskLaw0 U) := by
    by_contra h
    have h0 : μ = 0 := by rw [hμ]; exact Measure.compProd_of_not_sfinite _ _ h
    have h1 : μ univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1
  have hall : ∀ᵐ x ∂μ, ReadOrder k D U z θ x.2 := by
    have key : ∀ j n j' n' : ℕ, ∀ᵐ x ∂μ,
        let u := auxRay k U z θ x.2 (0,j,n)
        let v := auxRay k U z θ x.2 (1,j',n')
        ∀ s t, u.freshAt v s t → u.pos s ∈ points D → OrderRule u v s t := by
      intro j n j' n'
      let f := pickLab ![j, j'] ![n, n']
      have h2 := family_select hf f (pickLab_injective _ _)
      exact diskOrder hk hB hs hjn μ U D Prod.fst (fun a => z (f a).1 (f a).2.1) θ
        (fun x a => x.2 (f a)) hU hD hDU h2 (fun i => hz i)
    have h4 := ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun j' =>
      ae_all_iff.2 fun n' => key j n j' n'
    filter_upwards [h4] with x hx
    intro j n j' n'
    exact hx j n j' n'
  rw [hμ] at hall
  exact Measure.ae_ae_of_ae_compProd hall

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {R : N27_5.Test}

/-- `commonDraw` of 27.5 with the order rule in place of the local rule. -/
theorem commonOrder (hk : flowing k) (hr : Sites k R) (hB : Banks k) (hsh : ShortHelpers k)
    (hjn : JointNear k)
    (P : Measure Ω) (hp : IsProbabilityMeasure P) {O D U : Window}
    (hD : Disk D) (hU : Disk U) (hDU : insideCompactly D U)
    (hUO : insideCompactly U O) (hDO : insideCompactly D O)
    (a b : View Ω) (ha : a.valid P k O) (hb : b.valid P k O)
    (hs : Signals R P O a) (ht : Signals R P O b) (m n : ℤ) :
    ∀ᵐ x ∂P, a.read O x = b.read O x →
      ∃ z θ, ∃ f : Fld U, ∃ y, restrictField D f = restrictField D (a.read O x) ∧
        ReadOrder k D U z θ y ∧ ReadyOn k D U O z θ 0 a m x y ∧
        ReadyOn k D U O z θ 1 b n x y := by
  have hUa : LQGMetric.ZBAdmissible U := by
    obtain ⟨w₀, ρ, -, hball⟩ := hU
    exact LQGMetric.zbAdmissible_of_isBounded
      (show Bornology.IsBounded (points U) by rw [hball]; exact Metric.isBounded_ball)
  haveI : IsProbabilityMeasure (diskLaw0 U) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hUa (locallyIntegrableOn_const 0)
  have hsub : D ≤ U := fun w h => hDU.2 (subset_closure h)
  obtain ⟨wa, hwa, hRa, hac, hlistA⟩ := fixList hk hr P hp O D U hD hU hDU hUO a ha m
  obtain ⟨wb, hwb, -, -, hlistB⟩ := fixList hk hr P hp O D U hD hU hDU hUO b hb n
  set z : List2 := ![wa, wb] with hzdef
  have hz : ∀ i, denseList U (z i) := by
    intro i
    fin_cases i
    · exact hwa
    · exact hwb
  set θ : Fin 2 → ℝ := ![(a.θ * a.p.σ + (m : ℝ) * a.p.r) / chi k,
    (b.θ * b.p.σ + (n : ℝ) * b.p.r) / chi k] with hθdef
  have hchi : chi k ≠ 0 := (chi_pos' hk).ne'
  obtain ⟨μ, Q, he⟩ := drawRows hk U hU z hz θ
  haveI : IsMarkovKernel Q := he.2.1
  obtain ⟨A₀, B₀, hA₀, hB₀, h₀⟩ := hitBanks hk hB P hp hD hU hDU hUO a ha m he 0
  obtain ⟨A₁, B₁, hA₁, hB₁, h₁⟩ := hitBanks hk hB P hp hD hU hDU hUO b hb n he 1
  let G : Fld U → Prop := fun f =>
    (∀ᵐ y ∂Q f, ReadOrder k D U z θ y ∧ (f, y) ∈ B₀ ∧ (f, y) ∈ B₁) ∧
    (∀ c : Passage, ContinuousOn c.pos c.I → -c.offset = θ 0 * chi k →
      ∀ᵐ y ∂Q f, ∀ s, OnList R (restrictField D f) c s (z 0) → Appears D U (z 0) y 0 c s) ∧
    (∀ c : Passage, ContinuousOn c.pos c.I → -c.offset = θ 1 * chi k →
      ∀ᵐ y ∂Q f, ∀ s, OnList R (restrictField D f) c s (z 1) → Appears D U (z 1) y 1 c s)
  have hG : ∀ᵐ f ∂diskLaw0 U, G f := by
    filter_upwards [allOrders hk hB hsh hjn hD hU hDU hz he, hB₀, hB₁,
      realizeLists hk hr hD hU hDU he 0, realizeLists hk hr hD hU hDU he 1]
      with f h1 h2 h3 h4 h5
    exact ⟨h1.and (h2.and h3), h4, h5⟩
  have hext := extend_read (μ := diskLaw0 U) (P := P)
    (L := fun f : Fld U => restrictField D f) (IGBlueprint.Lib.N2_3R.measurable_restrictField hsub)
    hRa hac hG
  filter_upwards [hext, hA₀, hA₁, hs D hD hDO, ht D hD hDO, hlistA, hlistB]
    with x hx hx₀ hx₁ hsa hsb hla hlb
  intro heq
  obtain ⟨f, hfD, hGf⟩ := hx.exists
  have hfD' : restrictField D f = restrictField D (b.read O x) := by rw [hfD, heq]
  have hoa : -(a.line x m).offset = θ 0 * chi k := by
    change -(-a.θ * a.p.σ - (m : ℝ) * a.p.r) =
      (a.θ * a.p.σ + (m : ℝ) * a.p.r) / chi k * chi k
    rw [div_mul_cancel₀ _ hchi]
    ring
  have hob : -(b.line x n).offset = θ 1 * chi k := by
    change -(-b.θ * b.p.σ - (n : ℝ) * b.p.r) =
      (b.θ * b.p.σ + (n : ℝ) * b.p.r) / chi k * chi k
    rw [div_mul_cancel₀ _ hchi]
    ring
  have hya := hGf.2.1 (a.line x m) (h₀ x hx₀).1 hoa
  have hyb := hGf.2.2 (b.line x n) (h₁ x hx₁).1 hob
  obtain ⟨y, ⟨hall, hy₀, hy₁⟩, hapa, hapb⟩ := (hGf.1.and (hya.and hyb)).exists
  refine ⟨z, θ, f, y, hfD, hall, ?_, ?_⟩
  · intro s hfr hpos hmark
    refine (h₀ x hx₀).2 f y hy₀ hfD s hfr hpos hmark (hapa s ?_)
    rw [hfD]
    exact hla s (hsa m s hfr hpos hmark)
  · intro s hfr hpos hmark
    refine (h₁ x hx₁).2 f y hy₁ hfD' s hfr hpos hmark (hapb s ?_)
    rw [hfD']
    exact hlb s (hsb n s hfr hpos hmark)

/-- `capture` of 27.5 with the order rule. -/
theorem captureOrder (hk : flowing k) (hr : Sites k R) (hB : Banks k) (hsh : ShortHelpers k)
    (hjn : JointNear k)
    (P : Measure Ω) (hp : IsProbabilityMeasure P) (O : Window) (a b : View Ω)
    (ha : a.valid P k O) (hb : b.valid P k O)
    (hs : Signals R P O a) (ht : Signals R P O b) :
    ∀ᵐ x ∂P, a.read O x = b.read O x → ∀ m n s t,
      (a.line x m).freshAt (b.line x n) s t → (a.line x m).pos s ∈ points O →
      a.l.marked a.b.U (a.γ x) s m → b.l.marked b.b.U (b.γ x) t n →
      ∃ u v : Passage, ∃ r w : ℝ, u.freshAt v r w ∧ SameRead k (a.line x m) u s r ∧
        SameRead k (b.line x n) v t w ∧ OrderRule u v r w := by
  obtain ⟨L,hL,hspec,hcov⟩ := twoDisks O
  letI : Countable ↥L := hL.to_subtype
  have hall := (ae_all_iff (μ := P) (ι := ↥L)).2 (fun p =>
    (ae_all_iff (μ := P) (ι := ℤ)).2 (fun m =>
      (ae_all_iff (μ := P) (ι := ℤ)).2 (fun n =>
        commonOrder hk hr hB hsh hjn P hp (hspec p.val p.property).1
          (hspec p.val p.property).2.1 (hspec p.val p.property).2.2.1
          (hspec p.val p.property).2.2.2.1 (hspec p.val p.property).2.2.2.2
          a b ha hb hs ht m n)))
  filter_upwards [hall] with x hx
  intro he m n s t hf hm h₁ h₂
  obtain ⟨p,hp',hw⟩ := hcov _ hm
  obtain ⟨z,θ,f,y,hfD,hall',ha',hb'⟩ := hx ⟨p,hp'⟩ m n he
  obtain ⟨j,l,u,hu,eu,ru⟩ := ha' s hf.1 hw h₁
  have hw' : (b.line x n).pos t ∈ points p.1 := hf.2.2 ▸ hw
  obtain ⟨j',l',v,hv,ev,rv⟩ := hb' t hf.2.1 hw' h₂
  have heq := eu.trans (hf.2.2.trans ev.symm)
  have hrule := hall' j l j' l' u v ⟨hu,hv,heq⟩ (eu.symm ▸ hw)
  exact ⟨_,_,u,v,⟨hu,hv,heq⟩,ru,rv,hrule⟩

/-- The local rule and the order rule at marked fresh contacts of two sheets. -/
theorem linkOrder (P : Measure Ω) (O : Window) (b c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : Ω → Fld b.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (ha : OnSheet P k b p θ h γ O l) (hb : OnSheet P k c q φ g δ O j) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
      ∀ (m n : ℤ) (s t : ℝ),
        let A := Passage.fromRay b.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
          LocalRule k (fun _ => univ) (l.field O p (h x)) A B s t ∧ OrderRule A B s t := by
  let V : View Ω := ⟨b,p,l,θ,h,γ⟩
  let W : View Ω := ⟨c,q,j,φ,g,δ⟩
  have hT : Typical k (fun _ => univ) := fun _ _ => ae_of_all _ fun _ => trivial
  have hj : N27_3.Joint k := Lib.N27_3.joint hk
  have hg := Lib.N27_3.gates hk (Lib.N27_3.strictBounds hk)
  have hc : N27_3.ContinueAt k :=
    Lib.N27_3.slit_of hk (Lib.N27_3.slitTransition hk) (Lib.N27_3.slitTransfer k hk)
  have hjn : JointNear k := Lib.N27_3.jointNear hk
  have hf : Lib.N27_3.First k := Lib.N27_3.firstRule hk hj hg
  have hs : ShortHelpers k :=
    Lib.N27_3.confined hk (Lib.N27_1.Q025.n27_1_strict k hk).2 hf hc
  obtain ⟨R, hr⟩ := sites hk
  have hB : Banks k := @banks k hk
  have h₁ := signals hk hr hs P hp O V ha
  have h₂ := signals hk hr hs P hp O W hb
  have hl := link P k O b c p q l j θ φ h g γ δ hk hp ha hb (fun _ => univ) hT hj hg hc hjn
  filter_upwards [hl, captureOrder hk hr hB hs hjn P hp O V W ha hb h₁ h₂] with x hxl hx
  intro he m n s t A B hfr hm hm₁ hm₂
  refine ⟨hxl he m n s t hfr hm hm₁ hm₂, fun hns => ?_⟩
  obtain ⟨u, v, r, w, huv, ru, rv, hrule⟩ := hx he m n s t hfr hm hm₁ hm₂
  obtain ⟨gs⟩ := Germ.nonempty hk ru hfr.1.1 huv.1.1
  obtain ⟨gt⟩ := Germ.nonempty hk rv hfr.2.1.1 huv.2.1.1
  have hns' : ¬ u.sameIn v r w := fun e => hns (Germ.sameIn gs.symm gt.symm e)
  obtain ⟨N, hN, M, hM, ho⟩ := hrule hns'
  have hN' : ∀ᶠ y in 𝓝 s, gs.J ∈ 𝓝 y ∧ gs.φ y ∈ N := by
    refine (eventually_mem_nhds_iff.2 gs.hJ).and ?_
    refine (gs.continuousAt_φ gs.hJ).preimage_mem_nhds ?_
    rw [gs.φs]; exact hN
  have hM' : ∀ᶠ y in 𝓝 t, gt.J ∈ 𝓝 y ∧ gt.φ y ∈ M := by
    refine (eventually_mem_nhds_iff.2 gt.hJ).and ?_
    refine (gt.continuousAt_φ gt.hJ).preimage_mem_nhds ?_
    rw [gt.φs]; exact hM
  refine ⟨_, hN', _, hM', fun x1 hx1 x2 hx2 y1 hy1 y2 hy2 e1 e2 => ?_⟩
  have m1 := mem_of_mem_nhds hx1.1
  have m2 := mem_of_mem_nhds hx2.1
  have n1 := mem_of_mem_nhds hy1.1
  have n2 := mem_of_mem_nhds hy2.1
  have h3 := ho _ hx1.2 _ hx2.2 _ hy1.2 _ hy2.2
    (by rw [gs.pos _ m1, gt.pos _ n1]; exact e1) (by rw [gs.pos _ m2, gt.pos _ n2]; exact e2)
  rwa [gs.sφ.lt_iff_lt m1 m2, gt.sφ.lt_iff_lt n1 n2] at h3

section Plane

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin (pth)

/-- Following in both directions along a locally simple curve keeps the order of contacts. -/
theorem order_of_co {α β : ℝ → ℂ} {s t : ℝ} (hb : ∃ d > 0, InjOn β (Icc (t - d) (t + d)))
    (h1 : Co α β s t) (h2 : Co (neg α) (neg β) (-s) (-t)) :
    ∃ N ∈ 𝓝 s, ∃ M ∈ 𝓝 t, ∀ x ∈ N, ∀ x' ∈ N, ∀ y ∈ M, ∀ y' ∈ M,
      α x = β y → α x' = β y' → (x < x' ↔ y < y') := by
  obtain ⟨d, hd, hinj⟩ := hb
  obtain ⟨u, hu, σ, hσ, hF⟩ := h1
  obtain ⟨u', hu', τ, hτ, hG⟩ := h2
  set ρ : ℝ → ℝ := fun x => if x ≤ s then -τ (-x) else σ x with hρ
  have hl : -u' < s := by linarith
  have hρl : ∀ x ∈ Icc (-u') s, ρ x = -τ (-x) := fun x hx => if_pos hx.2
  have hρr : ∀ x ∈ Icc s u, ρ x = σ x := fun x hx => by
    rcases hx.1.eq_or_lt with e | e
    · subst e
      show (if s ≤ s then -τ (-s) else σ s) = σ s
      rw [if_pos le_rfl, hτ, hσ, neg_neg]
    · exact if_neg (not_le.2 e)
  have hmem : ∀ x ∈ Icc (-u') s, -x ∈ Icc (-s) u' := fun x hx =>
    ⟨neg_le_neg hx.2, by linarith [hx.1]⟩
  have cl : ContinuousOn ρ (Icc (-u') s) :=
    ((hG.cont.comp continuousOn_neg hmem).neg).congr hρl
  have cr : ContinuousOn ρ (Icc s u) := hF.cont.congr hρr
  have hc : ContinuousOn ρ (Icc (-u') u) := by
    rw [← Icc_union_Icc_eq_Icc hl.le hu.le]
    exact cl.union_of_isClosed cr isClosed_Icc isClosed_Icc
  have ml : StrictMonoOn ρ (Icc (-u') s) := fun x hx y hy hxy => by
    rw [hρl x hx, hρl y hy, neg_lt_neg_iff]
    exact hG.mono (hmem y hy) (hmem x hx) (neg_lt_neg hxy)
  have mr : StrictMonoOn ρ (Icc s u) := fun x hx y hy hxy => by
    rw [hρr x hx, hρr y hy]; exact hF.mono hx hy hxy
  have hm : StrictMonoOn ρ (Icc (-u') u) := by
    rw [← Icc_union_Icc_eq_Icc hl.le hu.le]
    exact ml.union mr (isGreatest_Icc hl.le) (isLeast_Icc hu.le)
  have hpos : ∀ x ∈ Icc (-u') u, β (ρ x) = α x := fun x hx => by
    rcases le_total x s with e | e
    · have hx' : x ∈ Icc (-u') s := ⟨hx.1, e⟩
      have h := hG.pos (-x) (hmem x hx')
      simp only [neg, neg_neg] at h
      rw [hρl x hx']; exact h
    · have hx' : x ∈ Icc s u := ⟨e, hx.2⟩
      rw [hρr x hx']; exact hF.pos x hx'
  have hρs : ρ s = t := by rw [hρr s (left_mem_Icc.2 hu.le), hσ]
  have hI : Icc (-u') u ∈ 𝓝 s := Icc_mem_nhds hl hu
  have hN : ∀ᶠ x in 𝓝 s, x ∈ Icc (-u') u ∧ ρ x ∈ Ioo (t - d) (t + d) := by
    refine Filter.Eventually.and hI ?_
    refine (hc.continuousAt hI).preimage_mem_nhds ?_
    rw [hρs]
    exact Ioo_mem_nhds (by linarith) (by linarith)
  refine ⟨_, hN, Ioo (t - d) (t + d), Ioo_mem_nhds (by linarith) (by linarith),
    fun x hx x' hx' y hy y' hy' e e' => ?_⟩
  have key : ∀ x y, x ∈ Icc (-u') u → ρ x ∈ Ioo (t - d) (t + d) → y ∈ Ioo (t - d) (t + d) →
      α x = β y → y = ρ x := by
    intro x y hx hρx hy e
    exact hinj (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hρx) (by rw [hpos x hx, e])
  rw [key x y hx.1 hx.2 hy e, key x' y' hx'.1 hx'.2 hy' e', hm.lt_iff_lt hx.1 hx'.1]

/-- A point not met before is fresh. -/
theorem fr_of_first {x : ℝ → ℂ} {s : ℝ}
    (h : ∀ r < s, x s ∉ (pass x).earlier r) : Fr x s := by
  intro N hN hc
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
  refine h (s - ε) (by linarith) (closure_mono (image_mono ?_) hc)
  rintro y ⟨hy, hyN⟩
  refine ⟨trivial, ?_⟩
  by_contra hcon
  have hcon' : s - ε < y := not_le.1 hcon
  refine hyN (hb ?_)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have : y ≤ s := hy
  exact ⟨by linarith, by linarith⟩

/-- The order of contacts of two plane rays at points which neither has met before. -/
theorem ae_order_two {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (θ θ' : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, Fr (ln F θ z h) s → Fr (ln F θ' w h) t →
      ln F θ z h s = ln F θ' w h t →
      ∃ N ∈ 𝓝 s, ∃ M ∈ 𝓝 t, ∀ x ∈ N, ∀ x' ∈ N, ∀ y ∈ M, ∀ y' ∈ M,
        ln F θ z h x = ln F θ' w h y → ln F θ z h x' = ln F θ' w h y' → (x < x' ↔ y < y') := by
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨T, -, hT, hT'⟩ := exists_ray_sample hk hF θ' w
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have key : ∀ (m n : ℕ) (N M : ℤ), ∀ᵐ h ∂plaw (sd k),
      let q := TopologicalSpace.denseSeq ℂ m
      z ∉ Metric.ball q (1 / ((n : ℝ) + 1)) → w ∉ Metric.ball q (1 / ((n : ℝ) + 1)) →
      ∀ s t : ℝ,
        let A := Passage.fromRay ⊤ z (S h) (sd k) θ 0
        let B := Passage.fromRay ⊤ w (T h) (sd k) θ' 0
        A.freshAt B s t → A.pos s ∈ points (ballWin q (1 / ((n : ℝ) + 1))) →
        (discSheet z q N).marked ⊤ (S h) s 0 →
        (discSheet w q M).marked ⊤ (T h) t 0 →
          LocalRule k (fun _ => univ)
            (restrictField (ballWin q (1 / ((n : ℝ) + 1))) h) A B s t ∧
          OrderRule A B s t := by
    intro m n N M
    set q := TopologicalSpace.denseSeq ℂ m
    have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hz : z ∉ Metric.ball q (1 / ((n : ℝ) + 1)) ∧ w ∉ Metric.ball q (1 / ((n : ℝ) + 1))
    · have ha : OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ id S
          (ballWin q (1 / ((n : ℝ) + 1))) (discSheet z q N) :=
        ⟨good hk, rfl, fits_plane hk, hid, hS, le_top,
          discSheet_over hρ hz.1 N⟩
      have hb : OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ' id T
          (ballWin q (1 / ((n : ℝ) + 1))) (discSheet w q M) :=
        ⟨good hk, rfl, fits_plane hk, hid, hT, le_top,
          discSheet_over hρ hz.2 M⟩
      have h1 := linkOrder (plaw (sd k)) (ballWin q (1 / ((n : ℝ) + 1)))
        (.plane (sd k).r) (.plane (sd k).r) (sd k) (sd k) (discSheet z q N)
        (discSheet w q M) θ θ' id id S T hk hprob ha hb
      filter_upwards [h1] with h h1
      intro q' _ _ s t A B h2 h3 h4 h5
      have e1 : ∀ l : Sheet, l.field (ballWin q (1 / ((n : ℝ) + 1))) (sd k)
          (id h : PlaneField) = restrictField (ballWin q (1 / ((n : ℝ) + 1))) h :=
        fun l => flow_field hk.1 l _ h
      have h6 := h1 ((e1 _).trans (e1 _).symm) 0 0 s t h2 h3 h4 h5
      exact ⟨(congrArg (fun H => LocalRule k (fun _ => univ) H A B s t) (e1 _)).mp h6.1, h6.2⟩
    · exact ae_of_all _ fun h h1 h2 => absurd ⟨h1, h2⟩ hz
  simp only [← ae_all_iff] at key
  filter_upwards [key, hS', hT', ae_ray hk hF θ z, ae_ray hk hF θ' w]
    with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy s t hs ht hst
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ Lib.N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ Lib.N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have hpa : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos = ln F θ z h := by
    rw [hi]; exact funext fun r => hx.pos_eq r
  have hpb : (Passage.fromRay ⊤ w (T h) (sd k) θ' 0).pos = ln F θ' w h := by
    rw [hj]; exact funext fun r => hy.pos_eq r
  have hfa : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).fresh s := by
    rw [hi]; exact hx.fresh_iff.2 hs
  have hfb : (Passage.fromRay ⊤ w (T h) (sd k) θ' 0).fresh t := by
    rw [hj]; exact hy.fresh_iff.2 ht
  have hfr : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ w (T h) (sd k) θ' 0) s t :=
    ⟨hfa, hfb, by rw [hpa, hpb]; exact hst⟩
  set v := ln F θ z h s with hv
  have hvz : v ≠ z := hx.ne_seed s
  have hvw : v ≠ w := by rw [hst]; exact hy.ne_seed t
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (dist v z) (dist v w) / 2 by
    have := dist_pos.2 hvz; have := dist_pos.2 hvw; positivity)
  have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨q, hq, m, rfl⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) v _ hρ
  have hvq : v ∈ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
    rw [Metric.mem_ball, dist_comm]; exact hq
  have hfar : ∀ u : ℂ, 1 / ((n : ℝ) + 1) < dist v u / 2 →
      u ∉ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := fun u h2 h3 => by
    rw [Metric.mem_ball] at h3 hvq
    have := dist_triangle_right v u (TopologicalSpace.denseSeq ℂ m)
    linarith
  have hzb := hfar z (hn.trans_le (by linarith [min_le_left (dist v z) (dist v w)]))
  have hwb := hfar w (hn.trans_le (by linarith [min_le_right (dist v z) (dist v w)]))
  have hmem : v ∈ points (ballWin (TopologicalSpace.denseSeq ℂ m)
      (1 / ((n : ℝ) + 1))) := by
    rw [ballWin, Lib.N25_2.points_ballWin]; exact hvq
  obtain ⟨N, hN⟩ := exists_marked hρ hzb hfx hsA
    (by rw [hfx.atPoint_eq (p := sd k) (θ := θ) (j := 0) hsA, hpa]; exact hmem) 0
  obtain ⟨M, hM⟩ := exists_marked hρ hwb hfy htA
    (by rw [hfy.atPoint_eq (p := sd k) (θ := θ') (j := 0) htA, hpb, ← hst]; exact hmem) 0
  obtain ⟨hrule, hord⟩ := h1 m n N M hzb hwb s t hfr (by rw [hpa]; exact hmem) hN hM
  have ha : IsPath (Passage.fromRay ⊤ z (S h) (sd k) θ 0) := hfx.isPath
  have hb : IsPath (Passage.fromRay ⊤ w (T h) (sd k) θ' 0) := hfy.isPath
  have hloc : LocalOrder (Passage.fromRay ⊤ z (S h) (sd k) θ 0)
      (Passage.fromRay ⊤ w (T h) (sd k) θ' 0) s t := by
    by_cases hin : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).sameIn
        (Passage.fromRay ⊤ w (T h) (sd k) θ' 0) s t
    · have hsI : s ∈ (Passage.fromRay ⊤ z (S h) (sd k) θ 0).I := by
        obtain ⟨d, hd, hsub, -⟩ := hfa.1
        exact hsub ⟨by linarith, by linarith⟩
      have htI : t ∈ (Passage.fromRay ⊤ w (T h) (sd k) θ' 0).I := by
        obtain ⟨d, hd, hsub, -⟩ := hfb.1
        exact hsub ⟨by linarith, by linarith⟩
      obtain ⟨u, hu, u', hu', h1', h2', h3'⟩ := (hrule.1 hin).2
      have hout := (sameOut_iff ha hb hsI htI).1 ⟨u, hu, u', hu', h1', h2', h3'.1⟩
      have hback := (sameIn_iff ha hb hsI htI).1 hin
      have hinj : ∃ d > 0, InjOn (Passage.fromRay ⊤ w (T h) (sd k) θ' 0).pos (Icc (t - d) (t + d)) := by
        obtain ⟨d, hd, -, -, hi', -⟩ := hfb.1
        exact ⟨d, hd, hi'⟩
      exact order_of_co hinj hout hback
    · exact hord hin
  unfold LocalOrder at hloc
  rwa [hpa, hpb] at hloc

/-- Contacts of two rays near a point which neither has visited before happen in the same order on both (hypothesis of
B3; words of igx-s2). -/
def PairOrder {k : ℝ} (F : WPField (sd k).r → PlaneRay) (S : Set ℂ) (h : PlaneField) : Prop :=
  ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ θ' ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, θ') → ∀ p q : ℝ,
    pth (N32_1Fin.rays F θ h) a q = pth (N32_1Fin.rays F θ' h) u p →
    (∀ r < p, pth (N32_1Fin.rays F θ' h) u p ∉ (pass (pth (N32_1Fin.rays F θ' h) u)).earlier r) →
    (∀ r < q, pth (N32_1Fin.rays F θ h) a q ∉ (pass (pth (N32_1Fin.rays F θ h) a)).earlier r) →
    ∃ η > 0, ∀ r ∈ Ioc (p - η) p, ∀ r' ∈ Ioc (p - η) p, ∀ ρ ∈ Icc (q - η) (q + η), ∀ ρ' ∈ Icc (q - η) (q + η),
      pth (N32_1Fin.rays F θ' h) u r = pth (N32_1Fin.rays F θ h) a ρ →
      pth (N32_1Fin.rays F θ' h) u r' = pth (N32_1Fin.rays F θ h) a ρ' → r < r' → ρ < ρ'

/-- Supplier of `PairOrder`. -/
theorem ae_pairOrder {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), PairOrder F (N32_3Fin.seeds z) h := by
  have hS := N32_3Fin.seeds_countable z
  have hT : ({π/2, -π/2} : Set ℝ).Countable := (Set.toFinite _).countable
  refine (ae_ball_iff hT).2 fun θ _ => (ae_ball_iff hT).2 fun θ' _ =>
    (ae_ball_iff hS).2 fun a _ => (ae_ball_iff hS).2 fun u _ => ?_
  filter_upwards [ae_order_two hk hF θ' θ u a] with h h1
  intro _ p q heq hp hq
  obtain ⟨N, hN, M, hM, ho⟩ := h1 p q (fr_of_first hp) (fr_of_first hq) heq.symm
  obtain ⟨η1, hη1, hb1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  obtain ⟨η2, hη2, hb2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hM
  have hη := lt_min hη1 hη2
  refine ⟨min η1 η2, hη, fun r hr r' hr' ρ hρ ρ' hρ' e e' hlt => ?_⟩
  have hN' : ∀ x ∈ Ioc (p - min η1 η2) p, x ∈ N := fun x hx => by
    refine hb1 ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1, min_le_left η1 η2], by linarith [hx.2]⟩
  have hM' : ∀ x ∈ Icc (q - min η1 η2) (q + min η1 η2), x ∈ M := fun x hx => by
    refine hb2 ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1, min_le_right η1 η2], by linarith [hx.2, min_le_right η1 η2]⟩
  exact (ho r (hN' r hr) r' (hN' r' hr') ρ (hM' ρ hρ) ρ' (hM' ρ' hρ') e e').1 hlt

/-- Where a ray switches from one side of a straightened wall to the other, no chart lands. -/
theorem no_land_of_switch {α β : ℝ → ℂ} {s t s₀ s₁ : ℝ} (hs : s ∈ Ioo s₀ s₁) (heq : α s = β t)
    (hαc : ContinuousOn α (Icc s₀ s₁)) (F : ℂ ≃ₜ ℂ) (hF0 : F (α s) = 0)
    (hstr : ∃ N ∈ 𝓝 s, StrictMonoOn (fun r => (F (α r)).re) N ∧ ∀ r ∈ N, (F (α r)).im = 0) (e : Side)
    (hsw1 : ∃ᶠ u in 𝓝[<] t, 0 < -e.sign * (F (β u)).im)
    (hsw2 : ∃ᶠ u in 𝓝[>] t, 0 < -e.opp.sign * (F (β u)).im) (T : Set ℝ) :
    ∃ δ > 0, ∀ D : Set ℂ, D ⊆ Metric.ball (β t) δ → ∀ N : Nest, N.valid → ∀ (u : ℂ) (e' : Side) (χ : ℂ → ℂ),
      ¬ N28_2FinPer.Lands D (α '' Ioc s₀ s₁ ∪ β '' T) u N e' β t χ := by
  obtain ⟨M, hM, hmono, him⟩ := hstr
  obtain ⟨d, hd, hdM⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hM (Ioo_mem_nhds hs.1 hs.2))
  rw [Real.closedBall_eq_Icc] at hdM
  have hin : ∀ r ∈ Icc (s - d) (s + d), r ∈ M ∧ r ∈ Ioo s₀ s₁ := fun r hr => hdM hr
  set φ : ℝ → ℝ := fun r => (F (α r)).re with hφ
  have m0 : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have m1 : s - d ∈ Icc (s - d) (s + d) := ⟨le_rfl, by linarith⟩
  have m2 : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  have h0 : φ s = 0 := by simp only [hφ, hF0, Complex.zero_re]
  have n1 : φ (s - d) < 0 := h0 ▸ hmono (hin _ m1).1 (hin _ m0).1 (by linarith)
  have n2 : 0 < φ (s + d) := h0 ▸ hmono (hin _ m0).1 (hin _ m2).1 (by linarith)
  set c := min (-φ (s - d)) (φ (s + d)) with hc
  have hc0 : 0 < c := lt_min (by linarith) n2
  have hφc : ContinuousOn φ (Icc (s - d) (s + d)) :=
    (Complex.continuous_re.comp F.continuous).comp_continuousOn
      (hαc.mono fun r hr => Ioo_subset_Icc_self (hin r hr).2)
  have hreal : ∀ z : ℂ, ‖F z‖ < c → (F z).im = 0 → z ∈ α '' Ioc s₀ s₁ := by
    intro z hz hz0
    have h1 := (Complex.abs_re_le_norm (F z)).trans_lt hz
    rw [abs_lt] at h1
    have h2 : (F z).re ∈ Icc (φ (s - d)) (φ (s + d)) :=
      ⟨by linarith [min_le_left (-φ (s - d)) (φ (s + d)), h1.1],
        by linarith [min_le_right (-φ (s - d)) (φ (s + d)), h1.2]⟩
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc (by linarith) hφc h2
    refine ⟨r, ⟨(hin r hr).2.1, (hin r hr).2.2.le⟩, F.injective (Complex.ext hr' ?_)⟩
    rw [hz0]; exact him r (hin r hr).1
  have hp0 : F (β t) = 0 := heq ▸ hF0
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 F.continuous (β t) c hc0
  refine ⟨δ, hδ, fun D hD N hN u e' χ hL => ?_⟩
  set W := α '' Ioc s₀ s₁ ∪ β '' T with hWdef
  set C := N28_2FinPer.cellOf D W u with hCdef
  have hsm : ∀ z ∈ C, ‖F z‖ < c := fun z hz => by
    have h1 := hball z (hD (connectedComponentIn_subset _ _ hz).1)
    rwa [hp0, dist_zero_right] at h1
  have hne : ∀ z ∈ C, (F z).im ≠ 0 := fun z hz h =>
    (connectedComponentIn_subset _ _ hz).2 (Or.inl (hreal z (hsm z hz) h))
  have hhalf : (∀ z ∈ C, 0 ≤ (F z).im) ∨ ∀ z ∈ C, (F z).im ≤ 0 := by
    have hpc : IsPreconnected ((fun z => (F z).im) '' C) :=
      isPreconnected_connectedComponentIn.image _
        (Complex.continuous_im.comp F.continuous).continuousOn
    by_contra hcon
    rw [not_or] at hcon
    push Not at hcon
    obtain ⟨⟨z, hz, hz0⟩, w, hw, hw0⟩ := hcon
    obtain ⟨v, hv, hv0⟩ := hpc.ordConnected.out ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
      (show (0:ℝ) ∈ Icc (F z).im (F w).im from ⟨hz0.le, hw0.le⟩)
    exact hne v hv hv0
  -- the chart carries the closed cap into the closure of the cell
  have hsubH : points N.outer.inside ⊆ H := N4_1.inside_le_hWin hN.2.2.1
  have hcl : ∀ z ∈ closure (points N.outer.inside), χ z ∈ closure C := by
    intro z hz
    refine closure_mono ?_ (hL.cont.image_closure (mem_image_of_mem χ hz))
    rintro _ ⟨w, hw, rfl⟩
    exact hL.bij.mapsTo (hsubH hw)
  have hl0 : N.outer.l < 0 := hN.2.2.1.1
  have hr0 : 0 < N.outer.r := hN.2.2.1.2.1
  have hflat_nhds : N.outer.flat ∈ 𝓝 (0:ℝ) := Icc_mem_nhds hl0 hr0
  have past : ∀ᶠ v in 𝓝[<] t, β v ∈ closure C := by
    obtain ⟨q, hq, hq'⟩ := hL.back
    filter_upwards [hq', hq.eventually hflat_nhds] with v hv hv'
    rw [← hv.2]
    exact hcl _ (N37_3.mem_closure_points hN.2.2.1 hv')
  have future : ∀ᶠ v in 𝓝[>] t, β v ∈ closure C := by
    obtain ⟨q, hq, hq'⟩ := hL.fwd
    obtain ⟨ε, hε, -, h1⟩ := N28_2P2b.base_ball hN.2.2.1 (show (0:ℝ) ∈ Ioo N.outer.l N.outer.r from ⟨hl0, hr0⟩)
    filter_upwards [hq', Metric.tendsto_nhds.1 hq ε hε] with v hv hv'
    rw [← hv.2]
    refine hcl _ (h1 _ (by simpa [Metric.mem_ball] using hv') ?_)
    exact closure_minimal (t := {z : ℂ | 0 ≤ z.im}) (fun z hz => le_of_lt (show 0 < z.im from hz))
      (isClosed_le continuous_const Complex.continuous_im) hv.1
  have hsgn : e.opp.sign = -e.sign := by cases e <;> simp [Side.sign, Side.opp]
  have hs1 : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
  have hclim : Continuous fun z => (F z).im := Complex.continuous_im.comp F.continuous
  rcases hhalf with h | h
  · have hC : ∀ z ∈ closure C, 0 ≤ (F z).im := fun z hz =>
      closure_minimal (t := {z | 0 ≤ (F z).im}) h (isClosed_le continuous_const hclim) hz
    rcases hs1 with k1 | k1
    · obtain ⟨v, hv, hv'⟩ := (hsw1.and_eventually past).exists
      have := hC _ hv'
      rw [k1] at hv; linarith
    · obtain ⟨v, hv, hv'⟩ := (hsw2.and_eventually future).exists
      have := hC _ hv'
      rw [hsgn, k1] at hv; linarith
  · have hC : ∀ z ∈ closure C, (F z).im ≤ 0 := fun z hz =>
      closure_minimal (t := {z | (F z).im ≤ 0}) h (isClosed_le hclim continuous_const) hz
    rcases hs1 with k1 | k1
    · obtain ⟨v, hv, hv'⟩ := (hsw2.and_eventually future).exists
      have := hC _ hv'
      rw [hsgn, k1] at hv; linarith
    · obtain ⟨v, hv, hv'⟩ := (hsw1.and_eventually past).exists
      have := hC _ hv'
      rw [k1] at hv; linarith

/-- A point of a window of a curve, not met before the window, is not met before its time. -/
theorem first_of_window {x : ℝ → ℂ} (hc : Continuous x) {a b s : ℝ} (hi : InjOn x (Icc a b))
    (hs : s ∈ Icc a b) (ha : x s ∉ (pass x).earlier a) : ∀ r < s, x s ∉ (pass x).earlier r := by
  intro r hr h
  have hmono : ∀ r ≤ a, (pass x).earlier r ⊆ (pass x).earlier a := fun r hr =>
    closure_mono (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hr)))
  rcases le_or_gt r a with h' | h'
  · exact ha (hmono r h' h)
  have hsub : (pass x).earlier r ⊆ (pass x).earlier a ∪ x '' Icc a r := by
    refine closure_minimal ?_ (isClosed_closure.union (isCompact_Icc.image hc).isClosed)
    rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    rcases le_or_gt v a with h1 | h1
    · exact Or.inl (subset_closure ⟨v, ⟨trivial, h1⟩, rfl⟩)
    · exact Or.inr ⟨v, ⟨h1.le, hv⟩, rfl⟩
  rcases hsub h with h1 | ⟨v, hv, hv'⟩
  · exact ha h1
  · have := hi ⟨hv.1, hv.2.trans (hr.le.trans hs.2)⟩ hs hv'
    exact (hv.2.trans_lt hr).ne this

/-- **The wall is ahead at a first contact** where both laws of contact hold. -/
theorem ahead_at_contact {k : ℝ} {a b : Passage} {s t s₀ s₁ t₀ t₁ : ℝ} {O : Window} {h : Fld O}
    {T : GraphTest} {p : ℂ} {ρ : ℝ} (haI : a.I = univ) (hbI : b.I = univ) (ha : IsPath a) (hb : IsPath b)
    (hac : Continuous a.pos) (hbc : Continuous b.pos)
    (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (heq : a.pos s = b.pos t) (hp : a.pos s = p)
    (hO : Metric.ball p ρ ⊆ points O) (hρ : 0 < ρ)
    (hai : InjOn a.pos (Icc s₀ s₁)) (hbi : InjOn b.pos (Icc t₀ t₁))
    (first : ∀ v ∈ Ioo t₀ t, b.pos v ∉ a.pos '' Icc s₀ s₁)
    (hfa : Fr a.pos s) (hfb : Fr b.pos t)
    (hrule : LocalRule k (fun _ => univ) h a b s t)
    (hbank : ∀ e, a.onSide b s t e → atOpenBank k T h a b s t e) :
    ∃ δ > 0, ∀ D : Set ℂ, D ⊆ Metric.ball (b.pos t) δ → ∀ N : Nest, N.valid → ∀ (u : ℂ) (e' : Side) (χ : ℂ → ℂ),
      N28_2FinPer.Lands D (a.pos '' Ioc s₀ s₁ ∪ b.pos '' Ioc t₀ t) u N e' b.pos t χ →
      N28_2FinPer.Ahead D (a.pos '' Ioc s₀ s₁ ∪ b.pos '' Ioc t₀ t) u N e' b.pos t χ a.pos s := by
  have hsI : s ∈ a.I := by rw [haI]; trivial
  have htI : t ∈ b.I := by rw [hbI]; trivial
  -- the two do not arrive together
  have hin : ¬ a.sameIn b s t := by
    intro h1
    obtain ⟨u, hu, σ, hσ, hF⟩ := (sameIn_iff ha hb hsI htI).1 h1
    have hcont : ∀ᶠ r in 𝓝[>] (-s), r ∈ Ioc (-s) u ∧ -r ∈ Ioo s₀ s₁ := by
      have h2 : ∀ᶠ r in 𝓝[>] (-s), -r ∈ Ioo s₀ s₁ :=
        nhdsWithin_le_nhds (continuous_neg.continuousAt.preimage_mem_nhds
          (show Ioo s₀ s₁ ∈ 𝓝 (- -s) by rw [neg_neg]; exact Ioo_mem_nhds hs.1 hs.2))
      filter_upwards [Ioc_mem_nhdsGT hu, h2] with r h3 h4 using ⟨h3, h4⟩
    have hσc : ∀ᶠ r in 𝓝[>] (-s), -(σ r) ∈ Ioi t₀ := by
      have h3 : ContinuousWithinAt σ (Ioi (-s)) (-s) :=
        (hF.cont (-s) (left_mem_Icc.2 hu.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hu)
      refine h3.neg.eventually (Ioi_mem_nhds ?_)
      show t₀ < -(σ (-s))
      rw [hσ, neg_neg]; exact ht.1
    obtain ⟨r, ⟨h3, h4⟩, h5⟩ := (hcont.and hσc).exists
    have h6 : σ (-s) < σ r := hF.mono (left_mem_Icc.2 hu.le) (Ioc_subset_Icc_self h3) h3.1
    rw [hσ] at h6
    have h7 := hF.pos r (Ioc_subset_Icc_self h3)
    exact first (-(σ r)) ⟨h5, by linarith⟩ ⟨-r, Ioo_subset_Icc_self h4, h7.symm⟩
  obtain ⟨-, hr⟩ := hrule.2.1 hin
  obtain ⟨⟨e, d, hsig⟩, hall, -⟩ := hr
  have hΔ := hall e d hsig
  rcases lt_trichotomy (e.sign * d) 0 with hneg | hzero | hpos
  · obtain ⟨-, f, hstr, hsw⟩ := hΔ.2.2.1.1 hneg
    obtain ⟨-, h0, N, hN, hmono, him⟩ := hstr
    obtain ⟨δ, hδ, hno⟩ := no_land_of_switch (β := b.pos) (t := t) hs heq hac.continuousOn f.F h0
      ⟨N, hN, hmono, him⟩ e hsw.1 hsw.2 (Ioc t₀ t)
    exact ⟨δ, hδ, fun D hD N hN u e' χ hL => absurd hL (hno D hD N hN u e' χ)⟩
  · obtain ⟨u, -, v, -, hu, hv, hag⟩ := hΔ.2.2.2.1.1 hzero
    obtain ⟨w, hw, σ, hσ, hF⟩ := (sameOut_iff ha hb hsI htI).1
      ⟨u, by rw [haI]; trivial, v, by rw [hbI]; trivial, hu, hv, hag.1⟩
    refine ⟨1, one_pos, fun D _ N _ u' e' χ hL => ?_⟩
    have hW : ∀ᶠ r in 𝓝[>] t, b.pos r ∈ a.pos '' Ioc s₀ s₁ := by
      set w' := min w s₁ with hw'
      have hsw' : s < w' := lt_min hw hs.2
      have hsub : Icc s w' ⊆ Icc s w := Icc_subset_Icc_right (min_le_left _ _)
      have htw : t < σ w' := hσ ▸ hF.mono (left_mem_Icc.2 hw.le) (hsub (right_mem_Icc.2 hsw'.le)) hsw'
      filter_upwards [Ioo_mem_nhdsGT htw] with r hr'
      obtain ⟨q, hq, hqr⟩ := intermediate_value_Ioo hsw'.le (hF.cont.mono hsub)
        (show r ∈ Ioo (σ s) (σ w') by rw [hσ]; exact hr')
      refine ⟨q, ⟨hs.1.trans hq.1, hq.2.le.trans (min_le_right _ _)⟩, ?_⟩
      rw [← hqr]
      exact (hF.pos q (hsub (Ioo_subset_Icc_self hq))).symm
    obtain ⟨r, hr1, hr2⟩ := (hL.enters.and_eventually hW).exists
    exact absurd (Or.inl hr2) (connectedComponentIn_subset _ _ hr1).2
  · have hon := (hΔ.2.2.2.2.1 hpos).1
    have hat := hbank e hon
    have hΔ0 := (hat.2 hin).2 d hsig
    obtain ⟨-, -, hR⟩ := hΔ0
    obtain ⟨-, -, hR⟩ := hR hpos
    obtain ⟨-, f, hstr, -⟩ := hsig
    -- a small window, so that the cap starts at the contact
    have hnear : ∀ (x : ℝ → ℂ) (q q₀ : ℝ), Fr x q → q₀ < q →
        ∃ η > 0, ∀ r ≤ q, x r ∈ Metric.closedBall (x q) η → q₀ < r := by
      intro x q q₀ hx hq
      have h1 := hx (Ioo q₀ (q + 1)) (Ioo_mem_nhds hq (by linarith))
      obtain ⟨ε, hε, hb'⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ h1
      refine ⟨ε / 2, half_pos hε, fun r hr hm => ?_⟩
      by_contra hcon
      refine hb' (Metric.closedBall_subset_ball (half_lt_self hε) hm) (subset_closure ⟨r, ⟨hr, ?_⟩, rfl⟩)
      exact fun h2 => hcon h2.1
    obtain ⟨η1, hη1, h1⟩ := hnear a.pos s s₀ hfa hs.1
    obtain ⟨η2, hη2, h2⟩ := hnear b.pos t t₀ hfb ht.1
    set η := min (min η1 η2) (ρ / 2) with hη
    have hη0 : 0 < η := lt_min (lt_min hη1 hη2) (half_pos hρ)
    set V := ballWin p η with hVdef
    have hVp : points V = Metric.ball p η := by rw [hVdef, ballWin, Lib.N25_2.points_ballWin]
    have hVO : V ≤ O := by
      show points V ⊆ points O
      rw [hVp]
      exact (Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hρ.le))).trans hO
    have hclear : a.clearSide s e V := by
      refine ⟨f, hstr, ?_⟩
      have h3 : ∀ᶠ z in 𝓝 (a.pos s), z ∈ points V := by
        rw [hVp, hp]; exact Metric.ball_mem_nhds p hη0
      filter_upwards [h3] with z hz _ using hz
    obtain ⟨R, hR1, -⟩ := hR V hVO hclear
    obtain ⟨hr2, -, hRV, hcov, -, -, hreal, hdis, hb1, -⟩ := hR1
    obtain ⟨x, y, hreal, -⟩ := hreal
    obtain ⟨-, hfc, hfi, hfd, -, hf0, hf0', htx, hty, hex, hey⟩ := hreal
    rw [hr2] at hfc hfi hfd
    set g := R.chart.f with hg
    have h02 : (0:ℂ) ∈ closure (halfDisk 2) := mem_clHalf two_pos (by simp) (by simp)
    have hg0 : g 0 ∈ Metric.closedBall p η := by
      have h3 : g '' closure (halfDisk 2) ⊆ closure (g '' halfDisk 2) := hfc.image_closure
      have h4 := closure_mono hRV (h3 (mem_image_of_mem g h02))
      rw [hVp] at h4
      exact Metric.closure_ball_subset_closedBall h4
    have hold : s₀ < R.old := h1 _ hcov.1 (by
      rw [← hf0, hp]
      exact Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hg0)
    have hinc : t₀ < R.incoming := h2 _ hcov.2.1.1 (by
      rw [← hf0', ← heq, hp]
      exact Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hg0)
    have hit : R.incoming = t := by
      refine le_antisymm hcov.2.1.1 (not_lt.1 fun hlt => first _ ⟨hinc, hlt⟩ ?_)
      exact ⟨R.old, ⟨hold.le, hcov.1.trans hs.2.le⟩, hf0.symm.trans hf0'⟩
    have hos : R.old = s := by
      refine hai ⟨hold.le, hcov.1.trans hs.2.le⟩ (Ioo_subset_Icc_self hs) ?_
      rw [← hf0, hf0', hit, ← heq]
    have hfin : t < R.finish := hcov.2.1.2
    rw [hos] at hf0 htx hex
    rw [hit] at hf0' hty hey
    obtain ⟨u, -, v, -, hsu, -, hdj, -, -⟩ := hdis
    rw [hit, haI, hbI, univ_inter, univ_inter] at hdj
    -- shrink the half disk away from the later part of the wall
    have hfar : a.pos s ∈ (a.pos '' Icc u s₁)ᶜ := by
      rintro ⟨w, hw, hw'⟩
      have := hai ⟨hs.1.le.trans (hsu.le.trans hw.1), hw.2⟩ (Ioo_subset_Icc_self hs) hw'
      exact (hsu.trans_le hw.1).ne' this
    obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 (isCompact_Icc.image hac).isClosed.isOpen_compl _ hfar
    obtain ⟨r1, hr1, hr1b⟩ := Metric.continuousWithinAt_iff.1 (hfc 0 h02) ε hε
    set r := min r1 2 / 2 with hr
    have hr0 : 0 < r := half_pos (lt_min hr1 two_pos)
    have hrr1 : r < r1 := (half_lt_self (lt_min hr1 two_pos)).trans_le (min_le_left _ _)
    have hr2' : r ≤ 2 := (half_le_self (lt_min hr1 two_pos).le).trans (min_le_right _ _)
    have hsubh : halfDisk r ⊆ halfDisk 2 := inter_subset_inter_right _ (Metric.ball_subset_ball hr2')
    have hF : Forward a.pos b.pos s t s₀ s₁ t₀ e r g x y := by
      refine ⟨hr0, hfc.mono (closure_mono hsubh), hfi.mono (closure_mono hsubh), hfd.mono hsubh,
        hf0, htx, hex, hty, hey, ?_, ?_⟩
      · intro z hz hmem
        have hz2 : g z ∈ g '' halfDisk 2 := mem_image_of_mem g (hsubh hz)
        rcases hmem with ⟨w, hw, hw'⟩ | ⟨w, hw, hw'⟩
        · rcases le_or_gt w u with h3 | h3
          · exact Set.disjoint_left.1 hdj hz2 (Or.inl ⟨w, h3, hw'⟩)
          · have h4 : dist (g z) (g 0) < ε := by
              refine hr1b (subset_closure (hsubh hz)) ?_
              rw [dist_zero_right]
              exact (mem_ball_zero_iff.1 hz.2).trans hrr1
            rw [hf0] at h4
            exact hεb h4 ⟨w, ⟨h3.le, hw.2⟩, hw'⟩
        · exact Set.disjoint_left.1 hdj hz2 (Or.inr ⟨w, hw.2, hw'⟩)
      · set K := closure (halfDisk (2:ℝ)) with hK
        have hKc : IsCompact K := compact_clHalf 2
        have hin' : ∀ᶠ w in 𝓝[>] t, b.pos w ∈ g '' K := by
          filter_upwards [Ioo_mem_nhdsGT hfin] with w hw
          have h3 := hb1 w ⟨by rw [hit]; exact hw.1.le, hw.2⟩
          obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := h3
          refine ⟨z, mem_clHalf two_pos ?_ ?_, hz3⟩
          · exact closure_minimal (t := {z : ℂ | 0 ≤ z.im}) (fun z hz => le_of_lt (show 0 < z.im from hz))
              (isClosed_le continuous_const Complex.continuous_im) hz1
          · exact (mem_ball_zero_iff.1 hz2).le.trans one_le_two
        have hinv := invOn_cont hKc hfc hfi
        have hpK : b.pos t ∈ g '' K := ⟨0, h02, hf0'⟩
        have hlim : Tendsto (fun w => Function.invFunOn g K (b.pos w)) (𝓝[>] t) (𝓝 0) := by
          have h3 := (hinv _ hpK).tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨(hbc.tendsto t).mono_left nhdsWithin_le_nhds, hin'⟩)
          have h4 : Function.invFunOn g K (b.pos t) = 0 := by
            rw [← hf0']; exact hfi.leftInvOn_invFunOn h02
          rw [h4] at h3
          exact h3
        filter_upwards [hin', Metric.tendsto_nhds.1 hlim r hr0] with w hw hw'
        rw [dist_zero_right] at hw'
        have h3 := Function.invFunOn_mem hw
        exact ⟨_, mem_clHalf hr0 (clHalf_sub h3).1 hw'.le, Function.invFunOn_eq hw⟩
    exact ahead_of_forward hs ht heq hac.continuousOn hbc.continuousOn hF

/-- At the first contact where a plane ray lands on another, the wall is ahead. -/
theorem ae_ahead_two {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (θ θ' : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s₀ s₁ t₀ t₁ s t : ℝ, s ∈ Ioo s₀ s₁ → t ∈ Ioo t₀ t₁ →
      InjOn (ln F θ z h) (Icc s₀ s₁) → InjOn (ln F θ' w h) (Icc t₀ t₁) →
      ln F θ z h s = ln F θ' w h t →
      ln F θ z h s ∉ (pass (ln F θ z h)).earlier s₀ →
      ln F θ' w h t ∉ (pass (ln F θ' w h)).earlier t₀ →
      (∀ v ∈ Ioo t₀ t, ln F θ' w h v ∉ ln F θ z h '' Icc s₀ s₁) →
      ∃ δ > 0, ∀ D : Set ℂ, D ⊆ Metric.ball (ln F θ' w h t) δ → ∀ N : Nest, N.valid →
        ∀ (u : ℂ) (e : Side) (χ : ℂ → ℂ),
        N28_2FinPer.Lands D (ln F θ z h '' Ioc s₀ s₁ ∪ ln F θ' w h '' Ioc t₀ t) u N e (ln F θ' w h) t χ →
        N28_2FinPer.Ahead D (ln F θ z h '' Ioc s₀ s₁ ∪ ln F θ' w h '' Ioc t₀ t) u N e (ln F θ' w h) t χ
          (ln F θ z h) s := by
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨T, -, hT, hT'⟩ := exists_ray_sample hk hF θ' w
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have key : ∀ (m n : ℕ) (N M : ℤ), ∀ᵐ h ∂plaw (sd k),
      let q := TopologicalSpace.denseSeq ℂ m
      z ∉ Metric.ball q (1 / ((n : ℝ) + 1)) → w ∉ Metric.ball q (1 / ((n : ℝ) + 1)) →
      ∀ s t : ℝ,
        let A := Passage.fromRay ⊤ z (S h) (sd k) θ 0
        let B := Passage.fromRay ⊤ w (T h) (sd k) θ' 0
        A.freshAt B s t → A.pos s ∈ points (ballWin q (1 / ((n : ℝ) + 1))) →
        (discSheet z q N).marked ⊤ (S h) s 0 →
        (discSheet w q M).marked ⊤ (T h) t 0 →
          LocalRule k (fun _ => univ)
            (restrictField (ballWin q (1 / ((n : ℝ) + 1))) h) A B s t ∧
          ∀ e, A.onSide B s t e → atOpenBank k (fun _ => univ)
            (restrictField (ballWin q (1 / ((n : ℝ) + 1))) h) A B s t e := by
    intro m n N M
    set q := TopologicalSpace.denseSeq ℂ m
    have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hz : z ∉ Metric.ball q (1 / ((n : ℝ) + 1)) ∧ w ∉ Metric.ball q (1 / ((n : ℝ) + 1))
    · have ha : OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ id S
          (ballWin q (1 / ((n : ℝ) + 1))) (discSheet z q N) :=
        ⟨good hk, rfl, fits_plane hk, hid, hS, le_top,
          discSheet_over hρ hz.1 N⟩
      have hb : OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ' id T
          (ballWin q (1 / ((n : ℝ) + 1))) (discSheet w q M) :=
        ⟨good hk, rfl, fits_plane hk, hid, hT, le_top,
          discSheet_over hρ hz.2 M⟩
      have h1 := linkOrder (plaw (sd k)) (ballWin q (1 / ((n : ℝ) + 1)))
        (.plane (sd k).r) (.plane (sd k).r) (sd k) (sd k) (discSheet z q N)
        (discSheet w q M) θ θ' id id S T hk hprob ha hb
      have h2 := IGBlueprint.n36_1 (plaw (sd k)) k (ballWin q (1 / ((n : ℝ) + 1)))
        (.plane (sd k).r) (.plane (sd k).r) (sd k) (sd k) (discSheet z q N)
        (discSheet w q M) θ θ' id id S T hk hprob ha hb (fun _ => univ)
        (fun _ _ => ae_of_all _ fun _ => mem_univ _)
      filter_upwards [h1, h2] with h h1 h2
      intro q' _ _ s t A B h3 h4 h5 h6
      have e1 : ∀ l : Sheet, l.field (ballWin q (1 / ((n : ℝ) + 1))) (sd k)
          (id h : PlaneField) = restrictField (ballWin q (1 / ((n : ℝ) + 1))) h :=
        fun l => flow_field hk.1 l _ h
      have h7 := h1 ((e1 _).trans (e1 _).symm) 0 0 s t h3 h4 h5 h6
      refine ⟨(congrArg (fun H => LocalRule k (fun _ => univ) H A B s t) (e1 _)).mp h7.1,
        fun e hon => ?_⟩
      have h8 := h2 ((e1 _).trans (e1 _).symm) 0 0 s t e h3 h4 h5 h6 hon
      exact (congrArg (fun H => atOpenBank k (fun _ => univ) H A B s t e) (e1 _)).mp h8
    · exact ae_of_all _ fun h h1 h2 => absurd ⟨h1, h2⟩ hz
  simp only [← ae_all_iff] at key
  filter_upwards [key, hS', hT', ae_ray hk hF θ z, ae_ray hk hF θ' w]
    with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy s₀ s₁ t₀ t₁ s t hs ht hai hbi hst hoff hcross first
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ Lib.N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ Lib.N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have hpa : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos = ln F θ z h := by
    rw [hi]; exact funext fun r => hx.pos_eq r
  have hpb : (Passage.fromRay ⊤ w (T h) (sd k) θ' 0).pos = ln F θ' w h := by
    rw [hj]; exact funext fun r => hy.pos_eq r
  have haI : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).I = univ := by rw [hi]; exact hx.dom
  have hbI : (Passage.fromRay ⊤ w (T h) (sd k) θ' 0).I = univ := by rw [hj]; exact hy.dom
  have ha : IsPath (Passage.fromRay ⊤ z (S h) (sd k) θ 0) := hfx.isPath
  have hb : IsPath (Passage.fromRay ⊤ w (T h) (sd k) θ' 0) := hfy.isPath
  have hac : Continuous (ln F θ z h) := by
    have := ha.cont; rwa [haI, hpa, continuousOn_univ] at this
  have hbc : Continuous (ln F θ' w h) := by
    have := hb.cont; rwa [hbI, hpb, continuousOn_univ] at this
  have hfrx : Fr (ln F θ z h) s :=
    fr_of_first (first_of_window hac hai (Ioo_subset_Icc_self hs) hoff)
  have hfry : Fr (ln F θ' w h) t :=
    fr_of_first (first_of_window hbc hbi (Ioo_subset_Icc_self ht) hcross)
  have hfa : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).fresh s := by
    rw [hi]; exact hx.fresh_iff.2 hfrx
  have hfb : (Passage.fromRay ⊤ w (T h) (sd k) θ' 0).fresh t := by
    rw [hj]; exact hy.fresh_iff.2 hfry
  have hfr : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ w (T h) (sd k) θ' 0) s t :=
    ⟨hfa, hfb, by rw [hpa, hpb]; exact hst⟩
  set v := ln F θ z h s with hv
  have hvz : v ≠ z := hx.ne_seed s
  have hvw : v ≠ w := by rw [hst]; exact hy.ne_seed t
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (dist v z) (dist v w) / 2 by
    have := dist_pos.2 hvz; have := dist_pos.2 hvw; positivity)
  have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨q, hq, m, rfl⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) v _ hρ
  have hvq : v ∈ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
    rw [Metric.mem_ball, dist_comm]; exact hq
  have hfar : ∀ u : ℂ, 1 / ((n : ℝ) + 1) < dist v u / 2 →
      u ∉ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := fun u h2 h3 => by
    rw [Metric.mem_ball] at h3 hvq
    have := dist_triangle_right v u (TopologicalSpace.denseSeq ℂ m)
    linarith
  have hzb := hfar z (hn.trans_le (by linarith [min_le_left (dist v z) (dist v w)]))
  have hwb := hfar w (hn.trans_le (by linarith [min_le_right (dist v z) (dist v w)]))
  have hpO : points (ballWin (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)))
      = Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
    rw [ballWin, Lib.N25_2.points_ballWin]
  have hmem : v ∈ points (ballWin (TopologicalSpace.denseSeq ℂ m)
      (1 / ((n : ℝ) + 1))) := by
    rw [hpO]; exact hvq
  obtain ⟨N, hN⟩ := exists_marked hρ hzb hfx hsA
    (by rw [hfx.atPoint_eq (p := sd k) (θ := θ) (j := 0) hsA, hpa]; exact hmem) 0
  obtain ⟨M, hM⟩ := exists_marked hρ hwb hfy htA
    (by rw [hfy.atPoint_eq (p := sd k) (θ := θ') (j := 0) htA, hpb, ← hst]; exact hmem) 0
  obtain ⟨hrule, hbank⟩ := h1 m n N M hzb hwb s t hfr (by rw [hpa]; exact hmem) hN hM
  obtain ⟨ρ, hρ', hρb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball v hvq
  have := ahead_at_contact (p := v) (ρ := ρ) (s₀ := s₀) (s₁ := s₁) (t₀ := t₀) (t₁ := t₁)
    haI hbI ha hb (by rw [hpa]; exact hac) (by rw [hpb]; exact hbc) hs ht
    (by rw [hpa, hpb]; exact hst) (by rw [hpa]) (by rw [hpO]; exact hρb) hρ'
    (by rw [hpa]; exact hai) (by rw [hpb]; exact hbi) (by rw [hpa, hpb]; exact first)
    (by rw [hpa]; exact hfrx) (by rw [hpb]; exact hfry) hrule hbank
  rwa [hpa, hpb] at this

/-- Where a ray lands at its first contact with a wall, the wall is ahead (hypothesis of B3; words of igx-s2). -/
def PairDir {k : ℝ} (F : WPField (sd k).r → PlaneRay) (S : Set ℂ) (h : PlaneField) : Prop :=
  ∀ θ ∈ ({π/2, -π/2} : Set ℝ), ∀ θ' ∈ ({π/2, -π/2} : Set ℝ), ∀ a ∈ S, ∀ u ∈ S, (a, θ) ≠ (u, θ') →
    ∀ D₀ ∈ N27_5Fin.regions, Bornology.IsBounded D₀ → ∀ s₀ s₁ t₀ t₁ : ℚ,
    N27_3Fin.Frm D₀ (pass (pth (N32_1Fin.rays F θ h) a)) (pass (pth (N32_1Fin.rays F θ' h) u)) s₀ s₁ t₀ t₁ →
    ∀ s' ∈ Ioo (s₀ : ℝ) s₁, ∀ t' ∈ Ioo (t₀ : ℝ) t₁, pth (N32_1Fin.rays F θ h) a s' = pth (N32_1Fin.rays F θ' h) u t' →
    (∀ v ∈ Ioo (t₀ : ℝ) t', pth (N32_1Fin.rays F θ' h) u v ∉ pth (N32_1Fin.rays F θ h) a '' Icc (s₀ : ℝ) s₁) →
    ∃ δ > 0, ∀ D ∈ N27_5Fin.regions, D ⊆ Metric.ball (pth (N32_1Fin.rays F θ' h) u t') δ →
      ∀ N ∈ Kn, ∀ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
      N28_2FinPer.Lands D (pth (N32_1Fin.rays F θ h) a '' Ioc (s₀ : ℝ) s₁ ∪
          pth (N32_1Fin.rays F θ' h) u '' Ioc (t₀ : ℝ) t') (ratC i) N e (pth (N32_1Fin.rays F θ' h) u) t' χ →
      N28_2FinPer.Ahead D (pth (N32_1Fin.rays F θ h) a '' Ioc (s₀ : ℝ) s₁ ∪
          pth (N32_1Fin.rays F θ' h) u '' Ioc (t₀ : ℝ) t') (ratC i) N e (pth (N32_1Fin.rays F θ' h) u) t' χ
        (pth (N32_1Fin.rays F θ h) a) s'

/-- Supplier of `PairDir`. -/
theorem ae_pairDir {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), PairDir F (N32_3Fin.seeds z) h := by
  have hS := N32_3Fin.seeds_countable z
  have hT : ({π/2, -π/2} : Set ℝ).Countable := (Set.toFinite _).countable
  refine (ae_ball_iff hT).2 fun θ _ => (ae_ball_iff hT).2 fun θ' _ =>
    (ae_ball_iff hS).2 fun a _ => (ae_ball_iff hS).2 fun u _ => ?_
  filter_upwards [ae_ahead_two hk hF θ θ' a u] with h h1
  intro _ D₀ _ _ s₀ s₁ t₀ t₁ hfr s' hs t' ht heq first
  have hsI := Ioo_subset_Icc_self hs
  have htI := Ioo_subset_Icc_self ht
  have hoff : pth (N32_1Fin.rays F θ h) a s' ∉ (pass (pth (N32_1Fin.rays F θ h) a)).earlier s₀ :=
    Set.disjoint_left.1 hfr.off ⟨s', ⟨hs.1, hs.2.le⟩, rfl⟩
  have hcross : pth (N32_1Fin.rays F θ' h) u t' ∉ (pass (pth (N32_1Fin.rays F θ' h) u)).earlier t₀ := by
    rw [← heq]
    exact Set.disjoint_left.1 hfr.cross ⟨s', hsI, rfl⟩
  obtain ⟨δ, hδ, hA⟩ := h1 s₀ s₁ t₀ t₁ s' t' hs ht hfr.inj hfr.inj' heq hoff hcross first
  exact ⟨δ, hδ, fun D _ hD N hN i e χ hL =>
    hA D hD N (N28_2P5.Kn_valid N hN) (ratC i) e χ hL⟩

end Plane

end IGBlueprint.Lib.N34_4
