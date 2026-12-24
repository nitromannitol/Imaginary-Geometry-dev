import IGBlueprint.Lib.N65_4FinIOld
import IGBlueprint.Lib.N66_3FinUsdShp
import IGBlueprint.Lib.N65_3FinCom

/-!
# Node 65.4, `RideStep`: the bank and the bank of the next level

`Two`: the facts about a fusion and the fusion of the next level; `two_ae`. `Two.split`: the bank of `d` is the image of a first part of the bank of `low d` and then the
old bank. `splitStep_of`: `SplitStep`. `jointStep_of`: `JointStep` from 65.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N64_3Fin (outChart)
open IGBlueprint.Lib.N65_3Fin (rest rest_ends spotOf col fits)
open IGBlueprint.Lib.N67_1Fin (Pic)

/-- The facts about the fusion `d` and the fusion of the next level. -/
structure Two (d : Fusion) : Prop where
  base : Facts d
  next : Facts (low d)
  eq : intrinsic d = joined (low d)

theorem neg_I_inv : -(Complex.I)⁻¹ = Complex.I := by rw [Complex.inv_I, neg_neg]

/-- **The facts of the two levels.** -/
theorem two_ae (hi : N66_3Fin.Inp) (hL : LowStep) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, Two (fusedAt K w g u) := by
  have hb := fun s : Side => (N49_2Fin.word_ok (s := s) hK).1
  have h1 := hL K w u hK hw hu (fun s g => Facts (fusedAt K (s.rootWord K) g Complex.I) ∧
    N56_9Fin.geometricBanks K (s.rootWord K) Complex.I g = joined (fusedAt K (s.rootWord K) g Complex.I)) fun s => by
      filter_upwards [facts_ae hi hK (hb s) N65_2Fin.I_mem, hi.banks_ae hK (hb s) N65_2Fin.I_mem] with g h1 h2
      exact ⟨h1.1, h2.2⟩
  filter_upwards [facts_ae hi hK hw hu, h1] with g h2 h3
  refine ⟨h2.1, h3.1, ?_⟩
  refine Eq.trans ?_ h3.2
  show N56_9Fin.geometricBanks K _ (-(Complex.I)⁻¹) _ = _
  rw [neg_I_inv]; rfl

variable {d : Fusion} {s : Side}

theorem right_right (σ : Side) (x : Sph) : σ.toRight (σ.toRight x) = x :=
  N1_1.toRight_invol σ x

/-- The clock of the image of a bank in the half-plane. -/
theorem Facts.clock (h : Facts d) (s : Side) : ∃ φ, Pic (coverOut d.u) (joined d s) φ ∧ StrictMonoOn φ (Icc 0 1) :=
  cover_pic h.pos (joined_bank h.pos h.glue h.rooted s).1 (bank_ne h.pos h.glue h.rooted s) (by
    have := (out_joined h.pos h.glue h.rooted s)
    exact this)

theorem pic_trk {F : SphereMap} {c : Curve} {φ : ℝ → ℝ} (h : Pic F c φ) (hs : StrictMonoOn φ (Icc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Trk F c a b (c.map F) (φ a) (φ b) φ :=
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  ⟨hab, hI ⟨le_rfl, hab.le⟩, hI ⟨hab.le, le_rfl⟩, h.mem (hI ⟨le_rfl, hab.le⟩), h.mem (hI ⟨hab.le, le_rfl⟩), h.cts.mono hI, hs.mono hI, rfl, rfl,
    fun t ht => h.run t (hI ht)⟩

/-- A clock read on another image. -/
theorem trk_div {F G J : SphereMap} {c X Y : Curve} {a b a' b' a'' b'' : ℝ} {χ κ : ℝ → ℝ} (h : Trk F c a b X a' b' χ) (h' : Trk G c a b Y a'' b'' κ)
    (e : ∀ t ∈ Icc a b, F (c.run t) = J (G (c.run t))) : ∃ ρ, Trk J Y a'' b'' X a' b' ρ := by
  have h0 : Trk id Y a'' b'' Y a'' b'' id := ⟨h'.lt', h'.hu', h'.hv', h'.hu', h'.hv', continuousOn_id, strictMonoOn_id, rfl, rfl, fun _ _ => rfl⟩
  have hex : ∀ r ∈ Icc a'' b'', ∃ t ∈ Icc a b, κ t = r := fun r hr => h'.surj hr
  choose! ψ h1 h2 using hex
  have hm : StrictMonoOn ψ (Icc a'' b'') := fun x hx y hy hxy => (h'.lt_iff (h1 x hx) (h1 y hy)).1 (by rw [h2 x hx, h2 y hy]; exact hxy)
  have e1 : ψ a'' = a := h'.mono.injOn (h1 _ h0.mL) h'.mL (by rw [h2 _ h0.mL, h'.left])
  have e2 : ψ b'' = b := h'.mono.injOn (h1 _ h0.mR) h'.mR (by rw [h2 _ h0.mR, h'.right])
  refine ⟨χ ∘ ψ, h'.lt', h'.hu', h'.hv', h.hu', h.hv', h.cont.comp ?_ h1, fun x hx y hy hxy => h.mono (h1 x hx) (h1 y hy) (hm hx hy hxy), ?_, ?_, fun r hr => ?_⟩
  · refine continuousOn_iff_isClosed.2 fun T hT => ⟨κ '' (Icc a b ∩ T), ((isCompact_Icc.inter_right hT).image_of_continuousOn
      (h'.cont.mono inter_subset_left)).isClosed, ?_⟩
    ext r
    constructor
    · rintro ⟨h3, hr⟩
      exact ⟨⟨ψ r, ⟨h1 r hr, h3⟩, h2 r hr⟩, hr⟩
    · rintro ⟨⟨t, ⟨ht, htT⟩, rfl⟩, hr⟩
      refine ⟨?_, hr⟩
      show ψ (κ t) ∈ T
      rwa [h'.mono.injOn (h1 _ hr) ht (h2 _ hr)]
  · rw [Function.comp, e1, h.left]
  · rw [Function.comp, e2, h.right]
  · rw [Function.comp, h.run _ (h1 r hr), e _ (h1 r hr), ← h'.run _ (h1 r hr), h2 r hr]

/-- **The bank is glued from the bank of the next level and the old bank.** -/
theorem Two.split (h : Two d) (s : Side) : ∃ p q χ κ ψ, Split d s p q χ κ ψ := by
  set e := (Fusion.side d).orient s with he
  have hf := fits h.base.pos h.base.glue h.base.rooted e
  obtain ⟨p, hp, χ₁, ψ₁, k1, k2, -⟩ := bank_split h.base.pos h.base.glue h.base.rooted h.base.inner s
  obtain ⟨φ, hφ, hφs⟩ := h.base.clock s
  have k1' := k1.comp (pic_trk hφ hφs le_rfl hp.1 hp.2.le)
  have k2' := k2.comp (pic_trk hφ hφs hp.1.le hp.2 le_rfl)
  rw [hφ.zero] at k1'
  rw [hφ.one] at k2'
  -- the rooted arm is the bank of the next level, turned
  have hlo : Facts (low d) := h.next
  obtain ⟨φ', hφ', hφs'⟩ := hlo.clock s
  have hb := N65_3Fin.before_mem h.base.glue e
  have e1 : rootedArm d e = (joined (low d) s).map (Fusion.side d).toRight := by
    show (intrinsic d ((Fusion.side d).orient e)).map _ = _
    rw [h.eq, he, N65_3Fin.orient_orient]
  have hs := (joined_bank hlo.pos hlo.glue hlo.rooted s).1
  obtain ⟨ρ, hρ⟩ := Trk.of_map hs (F := (Fusion.side d).toRight) (N63_6Fin.cont_toRight _).continuousOn fun x _ y _ e' => by
    rw [← right_right (Fusion.side d) x, e', right_right]
  rw [← e1] at hρ
  obtain ⟨a, ha, ea⟩ := hρ.surj (r := beforeFoot d e) ⟨hb.1.le, hb.2⟩
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun e' => hb.1.ne' (by rw [← ea, ← e', hρ.left])
  have hρ' := hρ.sub hρ.mL ha ha0
  rw [hρ.left, ea] at hρ'
  have hc := pic_trk hφ' hφs' le_rfl ha0 ha.2
  rw [hφ'.zero] at hc
  obtain ⟨κ, hκ⟩ := trk_div (J := coverOut Complex.I ∘ (Fusion.side d).toRight) hc hρ' fun t _ => by
    show coverOut Complex.I _ = coverOut Complex.I ((Fusion.side d).toRight ((Fusion.side d).toRight _))
    rw [right_right]
  have hκ' : Trk (coverOut Complex.I ∘ (Fusion.side d).toRight) (rootedArm d e) 0 (beforeFoot d e) (parentArm (low d) s) 0 (φ' a) κ := hκ
  have hr := N65_3Fin.root_arm h.base.rooted e
  obtain ⟨χ, hχ⟩ := trk_div (J := outChart d) k1' hκ' fun t ht => by
    show coverOut d.u (upp d _) = outChart d (coverOut Complex.I ((Fusion.side d).toRight _))
    exact N65_3Fin.upp_out h.base.glue (hr.2.2.2 ⟨t, k1.inI ht, rfl⟩)
  refine ⟨φ p, φ' a, χ, κ, _, hφ.zero ▸ hφ.one ▸ ⟨hφs ⟨le_rfl, zero_le_one⟩ ⟨hp.1.le, hp.2.le⟩ hp.1, hφs ⟨hp.1.le, hp.2.le⟩ ⟨zero_le_one, le_rfl⟩ hp.2⟩, hχ, hκ', k2',
    φ, p, hφ, hφs, hp, rfl, ?_⟩
  exact k2.runL.trans hf.start

/-- **`SplitStep`.** -/
theorem splitStep_of (hi : N66_3Fin.Inp) (hL : LowStep) : SplitStep := fun _ _ _ hK hw hu => (two_ae hi hL hK hw hu).mono fun _ h s => h.split s

end IGBlueprint.Lib.N65_4Fin
