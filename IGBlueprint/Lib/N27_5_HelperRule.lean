import IGBlueprint.Lib.N27_5_BankStep
import IGBlueprint.Lib.N27_5_SameSide
import IGBlueprint.Lib.N27_5_FromBanks
import IGBlueprint.Lib.N27_5_EnlargeRead
import IGBlueprint.Lib.N21_2FieldSequence

/-! 27.5, ordinary pairs: the local rule at a first meeting of two
labelled rays with a clear pair of cuts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

/-- A first meeting is a fresh meeting. -/
theorem freshAt_of_firstAt {a b : Passage} {T s t : ℝ} (h : a.firstAt b T s t) :
    a.freshAt b s t := by
  obtain ⟨_, hsT, ⟨hl, hs, hn⟩, hb, he, _⟩ := h
  refine ⟨⟨hl, ⟨hs.1, mem_Iic.2 le_rfl⟩, fun N hN hc => hn N hN ?_⟩, hb, he⟩
  exact closure_mono (image_mono (diff_subset_diff_left
    (inter_subset_inter_right _ (Iic_subset_Iic.2 hsT.le)))) hc

/-- A gate packet at a first meeting realizes the pair. -/
theorem realized_of_packet {V : Window} {k : ℝ} {T : GatePair → Set HField} {h : Fld V}
    {a b : Passage} {l r m n T' s t : ℝ} (hs : s ∈ Ioo l T') (hr : T' < r)
    (ht : t ∈ Ioo m n) (hp : N27_3.Packet k T h a b l r m n T' s t) :
    RealizedPair k T h a b s t := by
  obtain ⟨g, H', C, e, f, j, u, v, hg, hT, hC, hco, hu, hv, ha, hb, _⟩ := hp
  exact ⟨g, H', C, hg, hT, hC, hco,
    ⟨f s, ha.2.2 s ⟨hu.2, hs.2.trans hr⟩⟩, ⟨j t, hb.2.2 t ⟨hv.2, ht.2⟩⟩⟩

/-- At a first meeting of the rays `(0,p)` and `(1,q)` with clear cuts
in a fixed window the local rule holds. -/
theorem helper_rule {k : ℝ} (hk : flowing k) (hB : Banks k)
    (hfi : N27_3.First k) (hco : N27_3.ContinueAt k) (hj : N27_3.Joint k)
    {T : GatePair → Set HField} (hT : Typical k T)
    {X : Type} [MeasurableSpace X] (μ : Measure X) (U D : Window)
    (h : X → Fld U) (z : Fin 2 × ℕ → ℂ) (θ : Fin 2 → ℝ)
    (γ : X → Fin 2 × ℕ → Ray) (hU : Disk U) (hDU : points D ⊆ points U)
    (hf : OrdinaryFamily (Background.proper U (fun _ => 0)) k μ z (fun i => θ i.1) h γ)
    (Vs : ℕ → Window) (hV : ∀ i, Vs i ≤ D ∧ IsCompact (closure (points (Vs i))) ∧
      IsConnected ((points (Vs i))ᶜ)) :
    ∀ᵐ x ∂μ, ∀ p q : ℕ,
      let u := Passage.ray U (z (0,p)) (γ x (0,p)) k (θ 0)
      let v := Passage.ray U (z (1,q)) (γ x (1,q)) k (θ 1)
      ∀ (i : ℕ) (l r m n T' s t : ℝ), N27_3.ClearPair (Vs i) u v l r m n →
        s ∈ Ioo l T' → T' < r → t ∈ Ioo m n → u.firstAt v T' s t → u.pos s ∈ points D →
          LocalRule k T (restrictField D (h x)) u v s t := by
  refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
  let f : Fin 2 × ℕ → Fin 2 × ℕ := fun y => (y.1, Equiv.swap 0 (![p,q] y.1) y.2)
  have hfinj : Function.Injective f := by
    rintro ⟨i, n⟩ ⟨j, m⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl : i = j := e1
    exact Prod.ext rfl ((Equiv.swap 0 (![p,q] i)).injective e2)
  have hF : OrdinaryFamily (Background.proper U (fun _ => 0)) k μ (fun y => z (f y))
      (fun y => θ y.1) h (fun x y => γ x (f y)) := family_select hf f hfinj
  have h0 : f (0,0) = (0,p) := Prod.ext rfl (Equiv.swap_apply_left 0 p)
  have h1 : f (1,0) = (1,q) := Prod.ext rfl (Equiv.swap_apply_left 0 q)
  have hbank := bank_step hk hB μ U D h (fun y => z (f y)) θ (fun x y => γ x (f y)) hU hDU hF
  have hpair := pair_rules hfi hco μ U h (fun y => z (f y)) θ (fun x y => γ x (f y)) hF
  have h2 := family_select hF (fun i : Fin 2 => (i, 0)) (fun _ _ e => (Prod.mk.inj e).1)
  have hjoint := ae_all_iff.2 fun i : ℕ =>
    hj (Background.proper U (fun _ => 0)) μ _ _ h _ h2 T hT (Vs i)
      (fun w hw => hDU ((hV i).1 hw)) (hV i).2.1 (hV i).2.2
  filter_upwards [hbank, hpair, hjoint] with x hx hy hz
  simp only [h0, h1] at hx hy hz
  intro u v i l r m n T' s t hcl hs hr ht hfirst hpos
  have hfr := freshAt_of_firstAt hfirst
  have hb := hx s t hfr hpos
  have hpk := hz i l r m n T' s t hcl hs hr ht hfirst
  refine from_banks hk (fun e => hb.1 e) (fun e => hy.2 s t hfr (hb.1 e))
    (fun _ => ⟨?_, hy.1 T' s t hfirst⟩)
    (fun a ha c hc hsa htc he => absurd ⟨a, ha, c, hc, hsa, htc, he⟩ hb.2)
  have hR := realized_of_packet hs hr ht hpk
  obtain ⟨g, H', C, hg, hTg, hC, hcoo, hcu, hcv⟩ := hR
  have hDU' : D ≤ U := fun w hw => hDU hw
  obtain ⟨hC', heq⟩ := enlarge_read (hV i).1 hC k (restrictField D (h x))
  rw [N21_2.restrictField_trans (hV i).1 hDU'] at heq
  exact ⟨g, H', C, hg, hTg, hC', heq.symm.trans hcoo, hcu, hcv⟩

end IGBlueprint.Lib.N27_5
