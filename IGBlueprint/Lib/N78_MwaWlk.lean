import IGBlueprint.Lib.N78_MwaTam
import IGBlueprint.Lib.N79_1RulMovLnd

/-!
# Node 78.1, `GlueStep`: the partner visits the contacts

`Partner.visit`: a partner visits all contacts of the two walls, in their order. `Partner.prior`: hence the chambers one after the other (second
clause of `GlueStep`). `last_region`: the region of a last chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwa
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mok
open IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulHld IGBlueprint.Lib.N79_1RulPas
open IGBlueprint.Lib.N79_1RulMov (Walk lane first_part first_eq i0 i1)
open IGBlueprint.Lib.N60_4Fin (part_start part_finish part_tr run_cont)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A X B : Curve} {s : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ}

theorem deck_zero_comp (h : ℝ → ℂ) : deck 0 ∘ h = h := by funext t; simp [deck]

theorem gap_eq : I.gap A s = Gap (lo A s) (hi A s) := by
  cases s
  · show upSet (deck (-1) ∘ ext A) ∩ downSet (ext A) = upSet (deck (-1) ∘ ext A) ∩ downSet (deck 0 ∘ ext A)
    rw [deck_zero_comp]
  · show upSet (ext A) ∩ downSet (deck 1 ∘ ext A) = upSet (deck 0 ∘ ext A) ∩ downSet (deck 1 ∘ ext A)
    rw [deck_zero_comp]

/-- All data of the held line. -/
theorem stage_of (hI : I.marked) (hs : I.separated) (o : I.ordered (if s then (A, X) else (X, A))) :
    ∃ f g e e' s₀ s₀' H Y Y' ρ σ, N79_1RulPas.Stage I A s f g e e' s₀ s₀' H Y Y' ρ σ :=
  exists_stage hs (held_arm hI o).2.2.2.2.2 (tame_of hI hs o)

/-- A point between the two neighbours is in the closure of the gap. -/
theorem mem_gap (hA : ProperLine (ext A)) (hX : ProperLine (ext X)) (P : Partner I A s X) {z : ℂ} (h1 : z ∉ downSet (lo A s))
    (h2 : z ∉ upSet (hi A s)) : z ∈ closure (Gap (lo A s) (hi A s)) := by
  have pl := lo_proper (s := s) hA
  have ph := hi_proper (s := s) hA
  have b := P.b1.trans P.b2
  obtain ⟨c1, c2⟩ := N77_2Fin.sides_closure pl ph b
  refine N79_1RulSty.mem_gap (x := ⟨univ, lo A s, 0, 0⟩) (y := ⟨univ, hi A s, 0, 0⟩) pl ph rfl rfl ⟨b.1, b.2, c1, c2⟩ ?_ h1 h2
  refine N77_2Fin.not_shared pl.cont ph.cont fun u v huv h => ?_
  have h3 : lo A s '' Icc u v ⊆ range (ext X) := by
    rintro _ ⟨t, ht, rfl⟩
    refine N29_5Fin.mem_range_of_notMem hX (P.b1.down pl t) ?_
    obtain ⟨w, hw⟩ := h ⟨t, ht, rfl⟩
    have hw : hi A s w = lo A s t := hw
    rw [← hw]
    exact P.b2.up ph w
  obtain ⟨u', v', huv', h'⟩ := N77_2Fin.sub_symm hX pl huv h3
  exact P.n1 u' v' huv' h'

variable (hm : 0 < I.modulus) (hA : ProperLine (ext A)) (P : Partner I A s B) (hp : pole ∉ B.trace)
include hm hA P hp

omit hA in
theorem Partner.arm : Arm B (if s then I.force else I.driver) I.modulus (value B.finish).im :=
  partner_arm hm P.simple P.start P.finish P.strip P.first hp

theorem Partner.walk {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) : Walk I A s (B.part 0 c) := by
  have arm := P.arm hm hp
  refine ⟨N4_5B.simple_part P.simple le_rfl hc.1 hc.2.le, (part_start B 0 c).trans P.start, ?_⟩
  rw [part_tr B le_rfl hc.1.le hc.2.le]
  rintro _ ⟨t, ht, rfl⟩
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hc.2.le⟩
  have hr : B.run t = pt (ext B t) := by rw [Arm.ext_mid ht1]; exact arm.run_pt ht1
  constructor
  · rw [hr, gap_eq, closure_pt]
    exact mem_gap hA arm.proper P (P.b1.up arm.proper t) (P.b2.down arm.proper t)
  · refine (strip_sub hm P.strip hp ⟨t, ht1, rfl⟩).resolve_right fun h => ?_
    have := N15_3G1Cut.firstTime_le ht1 h
    rw [P.first] at this
    linarith [ht.2, hc.2]

omit hm hA hp in
theorem Partner.near {ρ : ℝ} (hρ : ρ < I.modulus) : ∃ c ∈ Ioo (0 : ℝ) 1, ρ < (value (B.run c)).re := by
  have hO : IsOpen (pt '' {z : ℂ | ρ < z.re}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
  have h1 : B.run 1 ∈ pt '' {z : ℂ | ρ < z.re} := by
    obtain ⟨z, hz, e⟩ := P.finish
    have hz' : z.re = I.modulus := hz
    exact ⟨z, by show ρ < z.re; rw [hz']; exact hρ, e⟩
  have h2 : ∀ᶠ c in 𝓝[<] (1 : ℝ), B.run c ∈ pt '' {z : ℂ | ρ < z.re} :=
    ((run_cont B).tendsto 1).mono_left nhdsWithin_le_nhds (hO.mem_nhds h1)
  obtain ⟨c, ⟨z, hz, e⟩, hc⟩ := (h2.and (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
  exact ⟨c, hc, by rw [← e]; exact hz⟩

/-- **A partner visits the contacts, in their order.** -/
theorem Partner.visit (S : N79_1RulPas.Stage I A s f g e e' s₀ s₀' H Y Y' ρ σ) :
    (∀ t, 0 ≤ t → dev f s₀ H t ∈ range (dev g s₀' H) → pt (dev f s₀ H t) ∈ B.trace) ∧
    (∀ t t', 0 ≤ t → t < t' → dev f s₀ H t ∈ range (dev g s₀' H) → dev f s₀ H t' ∈ range (dev g s₀' H) →
      B.firstTime {pt (dev f s₀ H t)} < B.firstTime {pt (dev f s₀ H t')}) ∧
    ∀ D ∈ complete I A s, ∀ C ∈ complete I A s, D ≠ C → D.prior C B ∨ C.prior D B := by
  obtain ⟨c, hc, hcr⟩ := P.near S.two.ρM
  have hc' : c ∈ Ioc (0 : ℝ) 1 := ⟨hc.1, hc.2.le⟩
  have W := P.walk hm hA hp hc
  have hend : ρ < (value ((B.part 0 c).run 1)).re := by
    rw [show (B.part 0 c).run 1 = _ from part_finish B 0 c]; exact hcr
  obtain ⟨v1, v2⟩ := S.visit W (Or.inl hend)
  have sub : (B.part 0 c).trace ⊆ B.trace := by
    rw [part_tr B le_rfl hc.1.le hc.2.le]; exact image_mono (Icc_subset_Icc_right hc.2.le)
  obtain ⟨D₀, h1, h2, -⟩ := S.frame.last
  obtain ⟨-, w2, w3⟩ := S.passes W (Or.inl hend) (D₀ := D₀) ⟨by rw [S.disks]; exact h1, h2⟩
  refine ⟨fun t h0 ht => sub (v1 t h0 ht), fun t t' h0 h ht ht' => ?_, fun D hD C hC hne => ?_⟩
  · rw [first_part P.simple hc' rfl (v1 t h0 ht), first_part P.simple hc' rfl (v1 t' (h0.trans h.le) ht')]
    exact mul_lt_mul_of_pos_left (v2 t t' h0 h ht ht') hc.1
  · refine (w3 D hD C hC hne).imp (fun h => ?_) fun h => ?_
    · show B.firstTime {D.leave} ≤ B.firstTime {C.enter}
      rw [first_part P.simple hc' rfl (w2 D hD).2.1, first_part P.simple hc' rfl (w2 C hC).1]
      exact mul_le_mul_of_nonneg_left h hc.1.le
    · show B.firstTime {C.leave} ≤ B.firstTime {D.enter}
      rw [first_part P.simple hc' rfl (w2 C hC).2.1, first_part P.simple hc' rfl (w2 D hD).1]
      exact mul_le_mul_of_nonneg_left h hc.1.le

omit hm hA P hp in
/-- **The region of a last chamber.** -/
theorem last_region (S : N79_1RulPas.Stage I A s f g e e' s₀ s₀' H Y Y' ρ σ) {D : Chamber} (hD : D ∈ I.disks A s) (hE : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ U : Set ℂ, D.U = pt '' U ∧ U ⊆ Gap (dev f s₀ H) (dev g s₀' H) ∧ (∀ z ∈ closure U, z.re ∈ Icc 0 I.modulus) ∧
      D.enter = pt (dev f s₀ H σ) ∧ Bornology.IsBounded U ∧
      (∀ t, dev f s₀ H t ∈ closure U → dev f s₀ H t ∈ range (dev g s₀' H) → t = σ) ∧
      ∀ a b W, Room (dev f s₀ H) (dev g s₀' H) a b W → Disjoint U W := by
  obtain ⟨U, W, hUD, hUW, hUs, hUG, h⟩ := S.read_disk hD
  have hD' := hD
  rw [S.disks] at hD'
  obtain ⟨⟨x₀, hx₀, hcomp⟩, hmk, -, hx, -⟩ := hD'
  have hcl := Nea.ends_closure hmk
  obtain ⟨t, ht0, htK, ht⟩ := S.contact hx
  obtain ⟨x, hxU, w, hw, rfl⟩ := hE
  have hw : w.re = I.modulus := hw
  have hwU : w ∈ closure U := closure_pt.1 (by rw [← hUD]; exact hxU)
  have hpre : IsPreconnected U := by
    rw [← preconn_pt, ← hUD, hcomp]; exact isPreconnected_connectedComponentIn
  have far : ∀ {a b : ℝ} {V : Set ℂ}, Room (dev f s₀ H) (dev g s₀' H) a b V → ¬ U ⊆ V := fun {a b V} hR hUV => by
    have h2 : w.re ≤ ρ := closure_minimal (S.two.room_facts hR).left (isClosed_le Complex.continuous_re continuous_const) (closure_mono hUV hwU)
    linarith [S.two.ρM]
  have only : ∀ t, dev f s₀ H t ∈ closure U → dev f s₀ H t ∈ range (dev g s₀' H) → t = σ := by
    rcases h with ⟨a, b, hR, rfl⟩ | h
    · exact absurd Subset.rfl (far hR)
    · exact fun t h1 h2 => h t (closure_mono hUW h1) h2
  refine ⟨U, hUD, hUG, fun z hz => ?_, ?_, ?_, only, fun a b V hR => ?_⟩
  · exact closure_minimal (fun z hz => (⟨(hUs hz).1.le, (hUs hz).2.le⟩ : z.re ∈ Icc 0 I.modulus)) (isClosed_Icc.preimage Complex.continuous_re) hz
  · rw [ht, only t (closure_pt.1 (by rw [← ht, ← hUD]; exact hcl.1)) htK]
  · exact gap_bounded S.two.pF S.two.pK hUG fun z hz => ⟨(hUs hz).1.le, (hUs hz).2.le⟩
  · by_contra hn
    exact far hR ((S.two.room_facts hR).max U hpre hUG (Set.not_disjoint_iff_nonempty_inter.1 hn))

end IGBlueprint.Lib.N78_Mwa
