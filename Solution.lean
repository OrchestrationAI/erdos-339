module

/- Erdős Problem 339. C. M. Hong, 26 December 2026.
   A Short, Lean-Verified Proof by Averaging and the Optimal Exponential Rate
   Single-file edition. Lean v4.37.1 and Mathlib v4.37.1.
   The final section collects the principal statements.
   Tools from Orchestration AI, Anthropic, OpenAI and Orly AI assisted the author. -/
public import Mathlib.Data.Finset.CastCard
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.LiminfLimsup
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.EuclideanDomain.Int

public section


/-! ## Averaged339 -/
section
open Finset
namespace Averaged339
open scoped Classical

def sums (A : Set ℕ) (j t : ℕ) (n : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (l : List ℕ), (∀ x ∈ s, x ∈ A) ∧ (∀ x ∈ l, x ∈ A) ∧
    s.card = j ∧ l.length = t ∧ (∑ x ∈ s, x) + l.sum = n

noncomputable def cut (A : Set ℕ) (j t N : ℕ) :=
  (range N).filter (sums A j t)

/-- Count all permitted extensions of a fixed representative, rather than
    choosing one extension.  The extra width H is independent of N. -/
lemma averageStep (A : Set ℕ) (j t N m H : ℕ) (U : Finset ℕ)
    (hu : m+j ≤ U.card) (ha : ∀ x ∈ U, x ∈ A) (small : ∀ x ∈ U, x ≤ H) :
    m * (cut A j (t+1) N).card ≤
      (j+1)*U.card*(cut A (j+1) t (N+H)).card := by
  let B := cut A j t N
  let G := cut A (j+1) t (N+H)
  have extend : ∀ b : ℕ, ∃ s : Finset ℕ, s.card ≤ j ∧
      (b ∈ B → ∀ x ∈ A, x ∉ s → b+x < N+H → b+x ∈ G) := by
    intro b
    by_cases hb : b ∈ B
    · obtain ⟨s,l,hs,hl,hc,ht,he⟩ := (mem_filter.mp hb).2
      refine ⟨s,hc.le, fun _ x hx hne hlt => mem_filter.mpr
        ⟨mem_range.mpr hlt,insert x s,l,?_,hl,?_,ht,?_⟩⟩
      · simpa only [forall_mem_insert] using And.intro hx hs
      · rw [card_insert_of_notMem hne,hc]
      · rw [sum_insert hne,← he]; omega
    · exact ⟨∅, by simp, fun h => (hb h).elim⟩
  choose F hF ext using extend
  have bnd : B.card*m ≤ G.card*U.card := by
    let P := B.sigma (fun b => U \ F b : ℕ → Finset ℕ)
    have lower : B.card*m ≤ P.card := by
      unfold P
      rw [card_sigma]
      calc
        _ = ∑ _b ∈ B, m := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro b _
          have i := card_sdiff_add_card_inter U (F b)
          have j' := (card_le_card (inter_subset_right (s₁ := U) (s₂ := F b))).trans (hF b)
          omega
    rw [← card_product]
    apply lower.trans
    apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℕ => (p.1+p.2,p.2))
    · rintro ⟨b,u⟩ hp
      obtain ⟨hb,hu'⟩ := mem_sigma.mp hp
      obtain ⟨hx,hf⟩ := mem_sdiff.mp hu'
      have hl := mem_range.mp (mem_filter.mp hb).1
      exact mem_product.mpr ⟨ext b hb u (ha u hx) hf (Nat.add_lt_add_of_lt_of_le hl (small u hx)),hx⟩
    · rintro ⟨b,u⟩ _ ⟨d,v⟩ _ e
      change (b+u,u) = (d+v,v) at e
      obtain ⟨h1,h2⟩ := Prod.mk.inj e
      have : b = d := by omega
      subst d; subst v; rfl
  let bad := fun b => (F b).image (fun x => b+x)
  have incl : cut A j (t+1) N ⊆ G ∪ B.biUnion bad := by
    intro n hn
    obtain ⟨hn',s,l,hs,hl,hc,ht,he⟩ := mem_filter.mp hn
    have hlt := mem_range.mp hn'
    cases l with
    | nil => simp at ht
    | cons x l =>
      rw [List.sum_cons] at he
      let b := (∑ z ∈ s, z) + l.sum
      have e : n = b+x := by unfold b; omega
      have hb : b ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),s,l,hs,
        fun y hy => hl y (by simp [hy]),hc,by simpa using ht,rfl⟩
      rw [e,mem_union]
      by_cases hx : x ∈ F b
      · exact Or.inr (mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨x,hx,rfl⟩⟩)
      · exact Or.inl (ext b hb x (hl x (by simp)) hx (by omega))
  have estimate : (cut A j (t+1) N).card ≤ G.card + B.card*j :=
    (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul B bad j (fun b _ => card_image_le.trans (hF b))) _))
  calc
    _ ≤ m*(G.card+B.card*j) := Nat.mul_le_mul_left _ estimate
    _ = G.card*m + (B.card*m)*j := by ring
    _ ≤ G.card*U.card + (G.card*U.card)*j :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ bnd)
    _ = _ := by ring

/-- The finite factorial estimate holds for arbitrary A, including finite sets. -/
theorem finite_general (A : Set ℕ) (r N m H : ℕ) (U : Finset ℕ) (hu : m+r ≤ U.card+1)
    (ha : ∀ x ∈ U, x ∈ A) (small : ∀ x ∈ U, x ≤ H) :
    m^r * (cut A 0 r N).card ≤ U.card^r * r.factorial * (cut A r 0 (N+r*H)).card := by
  have iter (j t : ℕ) (eq : j+t=r) :
      m^j * (cut A 0 r N).card ≤ U.card^j * j.factorial * (cut A j t (N+j*H)).card := by
    induction j generalizing t with
    | zero =>
      have : t = r := by omega
      simp [this]
    | succ j ih =>
      have step := averageStep A j t (N+j*H) m H U (by omega) ha small
      rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.succ_mul j H, ← add_assoc]
      calc
        _ = m*(m^j * (cut A 0 r N).card) := by ring
        _ ≤ m*(U.card^j*j.factorial*(cut A j (t+1) (N+j*H)).card) :=
          Nat.mul_le_mul_left _ (ih (t+1) (by omega))
        _ = (U.card^j*j.factorial)*(m*(cut A j (t+1) (N+j*H)).card) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left (U.card^j*j.factorial) step).trans (le_of_eq (by ring))
  exact iter r 0 rfl

theorem finite (A : Set ℕ) (r N m H : ℕ) (U : Finset ℕ) (hu : U.card = m+r)
    (ha : ∀ x ∈ U, x ∈ A) (small : ∀ x ∈ U, x ≤ H) :
    m^r * (cut A 0 r N).card ≤ (m+r)^r * r.factorial * (cut A r 0 (N+r*H)).card := by
  have h := finite_general A r N m H U (by omega) ha small
  rwa [hu] at h

open Filter Topology
lemma shift (A : Set ℕ) (r N D : ℕ) :
    (cut A r 0 (N+D)).card ≤ (cut A r 0 N).card+D := by
  have sub : cut A r 0 (N+D) ⊆ cut A r 0 N ∪ Ico N (N+D) := by
    intro a ha
    obtain ⟨hl,hs⟩ := mem_filter.mp ha
    by_cases hn : a < N
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hn,hs⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,mem_range.mp hl⟩)
  simpa [Nat.card_Ico] using (card_le_card sub).trans (card_union_le _ _)

lemma growth (A : Set ℕ) (hi : A.Infinite) (r : ℕ) (hr : 0 < r) :
    Tendsto (fun N => ((cut A r 0 N).card : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
    (f := fun N => (cut A r 0 N).card)
  apply tendsto_atTop.2
  intro k
  obtain ⟨s,hs,hc⟩ := hi.exists_subset_card_eq (r-1)
  have inf : (A \ (↑s : Set ℕ)).Infinite := hi.sdiff s.finite_toSet
  obtain ⟨v,hv,cv⟩ := inf.exists_subset_card_eq k
  filter_upwards [eventually_ge_atTop ((∑ a ∈ s, a) + v.sup id + 1)] with N hn
  rw [← cv]
  apply card_le_card_of_injOn (fun x => x + ∑ a ∈ s, a)
  · intro x hx
    have hxs : x ∉ s := (hv hx).2
    have hle : x ≤ v.sup id := le_sup (f := id) hx
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),insert x s, [], ?_, by simp, ?_, rfl, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|h
      · exact (hv hx).1
      · exact hs h
    · rw [card_insert_of_notMem hxs,hc]; omega
    · simp [sum_insert hxs]
  · intro a _ b _ he
    exact Nat.add_right_cancel he

/-- A same-cutoff multiplicative bound. No density assumption is needed. -/
theorem factorial_comparison (A : Set ℕ) (hi : A.Infinite) (r : ℕ) (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((cut A 0 r N).card : ℝ) ≤
      ((r.factorial : ℝ)+ε) * (cut A r 0 N).card := by
  by_cases hz : r = 0
  · subst r
    filter_upwards with N
    simp only [Nat.factorial_zero, Nat.cast_one, add_mul, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have lim : Tendsto (fun m : ℕ => (1+(r:ℝ)/m)^r * (r.factorial:ℝ)) atTop (𝓝 (r.factorial:ℝ)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ))).pow r).mul_const (r.factorial:ℝ)
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (lim.eventually (gt_mem_nhds (show (r.factorial:ℝ) < r.factorial+ε by linarith)))).exists
  obtain ⟨U,ha,hu⟩ := hi.exists_subset_card_eq (m+r)
  let H := U.sup id
  let K := (1+(r:ℝ)/m)^r * (r.factorial:ℝ)
  have gap : 0 < (r.factorial:ℝ)+ε-K := sub_pos.mpr hm'
  filter_upwards [(growth A hi r (by omega)).eventually
    (eventually_ge_atTop (K*((r*H:ℕ):ℝ) / ((r.factorial:ℝ)+ε-K)))] with N hn
  have h := (div_le_iff₀ gap).mp hn
  have e : ((cut A 0 r N).card : ℝ) ≤ K * (cut A r 0 (N+r*H)).card := by
    have t : (m:ℝ)^r * (cut A 0 r N).card ≤
        ((m:ℝ)+r)^r * r.factorial * (cut A r 0 (N+r*H)).card := by
      exact_mod_cast finite A r N m H U hu (fun _ hx => ha hx) (fun _ hx => le_sup (f := id) hx)
    dsimp [K]
    have hm0 : (m:ℝ) ≠ 0 := by positivity
    rw [show 1+(r:ℝ)/m=((m:ℝ)+r)/m by field_simp,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact (le_div_iff₀' (by positivity : (0:ℝ)<(m:ℝ)^r)).mpr t
  have sh : ((cut A r 0 (N+r*H)).card : ℝ) ≤ (cut A r 0 N).card + ((r*H:ℕ):ℝ) := by
    exact_mod_cast shift A r N (r*H)
  apply e.trans
  apply (mul_le_mul_of_nonneg_left sh (by unfold K; positivity : 0 ≤ K)).trans
  linarith only [h]
end Averaged339
#print axioms Averaged339.finite
#print axioms Averaged339.factorial_comparison
end

/-! ## Support339 -/
section
open Finset Filter Topology
namespace Support339
open scoped Classical

def rep (A : Set ℕ) (r n : ℕ) (s : Multiset ℕ) : Prop :=
  (∀ x ∈ s, x ∈ A) ∧ s.card = r ∧ s.sum = n

noncomputable def ordinary (A : Set ℕ) (r N : ℕ) :=
  (range N).filter fun n => ∃ s, rep A r n s

noncomputable def distinct (A : Set ℕ) (k N : ℕ) :=
  (range N).filter fun n => ∃ s : Finset ℕ, (∀ a ∈ s, a ∈ A) ∧ s.card = k ∧ s.val.sum = n

def W (s : Multiset ℕ) := (s.map (fun a => 3^a)).sum

def best (A : Set ℕ) (s : Multiset ℕ) : Prop :=
  (∀ x ∈ s, x ∈ A) ∧ ∀ t, rep A s.card s.sum t → W t ≤ W s

lemma exists_best {A : Set ℕ} {r n : ℕ} (h : ∃ s, rep A r n s) :
    ∃ s, rep A r n s ∧ best A s := by
  let S := {w | ∃ s, rep A r n s ∧ W s = w}
  have b : BddAbove S := by
    refine ⟨r * 3^n, ?_⟩
    rintro _ ⟨s,⟨_,hc,he⟩,rfl⟩
    unfold W
    have ub := Multiset.sum_le_card_nsmul (s.map fun a => 3^a) (3^n) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
      exact Nat.pow_le_pow_right (by decide) (he ▸ Multiset.le_sum_of_mem ha))
    simpa [hc] using ub
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht,hw⟩ := Nat.sSup_mem (s:=S) ⟨W s,s,hs,rfl⟩ b
  refine ⟨t,ht,ht.1,fun v hv => ?_⟩
  rw [hw]
  rw [ht.2.1,ht.2.2] at hv
  exact le_csSup b ⟨v,hv,rfl⟩

lemma hereditary {A : Set ℕ} {s t : Multiset ℕ} (h : best A s) (ht : t ≤ s) :
    best A t := by
  have hh := Multiset.sub_add_cancel ht
  refine ⟨fun a ha => h.1 a (Multiset.mem_of_le ht ha), ?_⟩
  intro v hv
  have hr : rep A s.card s.sum (s-t+v) := by
    refine ⟨?_,?_,?_⟩
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha|ha
      · exact h.1 a (hh ▸ Multiset.mem_add.mpr (Or.inl ha) : a ∈ s)
      · exact hv.1 a ha
    · rw [Multiset.card_add,hv.2.1,← Multiset.card_add,hh]
    · rw [Multiset.sum_add,hv.2.2,← Multiset.sum_add,hh]
  have e := h.2 _ hr
  conv_rhs at e => rw [← hh]
  simp only [W,Multiset.map_add,Multiset.sum_add,add_le_add_iff_left] at e
  exact e

noncomputable def pattern (s : Multiset ℕ) : Composition s.card where
  blocks := s.toFinset.toList.map fun a => s.count a
  blocks_pos := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact Multiset.count_pos.mpr (by simpa using ha)
  blocks_sum := by
    rw [← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
    exact s.toFinset_sum_count_eq

lemma decode {A : Set ℕ} {s t : Multiset ℕ} (hs : best A s) (ht : best A t)
    (hp : (pattern s).blocks = (pattern t).blocks)
    (he : s.toFinset.val.sum = t.toFinset.val.sum) : s.sum = t.sum := by
  have hc : s.toFinset.card = t.toFinset.card := by
    simpa [pattern] using congrArg List.length hp
  have h1 := hereditary hs (show s.toFinset.val ≤ s by simpa using s.dedup_le)
  have h2 := hereditary ht (show t.toFinset.val ≤ t by simpa using t.dedup_le)
  have hw := le_antisymm (h2.2 _ ⟨h1.1,hc,he⟩) (h1.2 _ ⟨h2.1,hc.symm,he.symm⟩)
  simp only [W,Finset.sum_map_val] at hw
  have eq : s.toFinset = t.toFinset := geomSum_injective (by decide : 2 ≤ 3) hw
  simp only [pattern,eq] at hp
  rw [sum_multiset_count s,sum_multiset_count t,eq]
  exact sum_congr rfl fun a ha => by rw [List.map_inj_left.mp hp a (mem_toList.mpr ha)]

noncomputable def layer (A : Set ℕ) {r : ℕ} (N : ℕ) (c : Composition r) :=
  (range N).filter fun n => ∃ s, rep A r n s ∧ best A s ∧ (pattern s).blocks = c.blocks

lemma layer_bound (A : Set ℕ) {r : ℕ} (N : ℕ) (c : Composition r) :
    (layer A N c).card ≤ (distinct A c.length N).card := by
  have sel : ∀ n : ℕ, ∃ s, n ∈ layer A N c →
      rep A r n s ∧ best A s ∧ (pattern s).blocks = c.blocks := by
    intro n
    by_cases hn : n ∈ layer A N c
    · obtain ⟨s,h⟩ := (mem_filter.mp hn).2
      exact ⟨s,fun _ => h⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose f hf using sel
  apply card_le_card_of_injOn (fun n => (f n).toFinset.val.sum)
  · intro n hn
    obtain ⟨⟨ha,_,he⟩,_,hp⟩ := hf n hn
    have le : (f n).toFinset.val ≤ f n := (f n).dedup_le
    have e := congrArg Multiset.sum (Multiset.sub_add_cancel le)
    rw [Multiset.sum_add,he] at e
    have hn' := mem_range.mp (mem_filter.mp hn).1
    refine mem_filter.mpr ⟨mem_range.mpr (show (f n).toFinset.val.sum < N by omega),(f n).toFinset,
      fun _ h => ha _ (Multiset.mem_toFinset.mp h),?_,rfl⟩
    simpa [pattern,Composition.length] using congrArg List.length hp
  · intro n hn m hm he
    obtain ⟨hn',hs,hp⟩ := hf n hn
    obtain ⟨hm',ht,hq⟩ := hf m hm
    exact hn'.2.2.symm.trans ((decode hs ht (hp.trans hq.symm) he).trans hm'.2.2)

noncomputable def freq (S : ℕ → Finset ℕ) (N : ℕ) : ℝ := (S N).card / (N:ℝ)

lemma freq_bounds {S : ℕ → Finset ℕ} (hs : ∀ n, S n ⊆ range n) (n : ℕ) :
    0 ≤ freq S n ∧ freq S n ≤ 1 := by
  unfold freq
  refine ⟨by positivity,?_⟩
  by_cases h : n = 0
  · simp [h]
  apply (div_le_one (by positivity : (0:ℝ) < n)).mpr
  exact_mod_cast (card_le_card (hs n)).trans (card_range n).le

lemma transfer (u v : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ c * v n + ε) :
    liminf u atTop ≤ c * liminf v atTop ∧ limsup u atTop ≤ c * limsup v atTop := by
  have gap (x y : ℝ) (hxy : c*y < x) :
      ∃ ε : ℝ, 0 < ε ∧ c * (y+ε) + ε < x-ε := by
    have hp : 0 < c+3 := by linarith
    refine ⟨(x-c*y)/(c+3),div_pos (by linarith) hp,?_⟩
    have e := div_mul_cancel₀ (x-c*y) hp.ne'
    linarith only [e,show 0 < (x-c*y)/(c+3) from div_pos (by linarith) hp]
  constructor
  · by_contra! bad
    obtain ⟨ε,he,hg⟩ := gap _ _ bad
    have h1 := eventually_lt_of_lt_liminf (sub_lt_self (liminf u atTop) he)
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun i => (hu i).1))
    have h2 := frequently_lt_of_liminf_lt
      (isCoboundedUnder_ge_of_le atTop fun i => (hv i).2) (lt_add_of_pos_right _ he)
    obtain ⟨n,hn,hn',hn''⟩ := (h2.and_eventually (h1.and (h ε he))).exists
    linarith only [mul_le_mul_of_nonneg_left hn.le hc,hg,hn',hn'']
  · by_contra! bad
    obtain ⟨ε,he,hg⟩ := gap _ _ bad
    have h1 := frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_of_le atTop fun i => (hu i).1) (sub_lt_self _ he)
    have h2 := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup v atTop) he)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun i => (hv i).2))
    obtain ⟨n,hn,hn',hn''⟩ := (h1.and_eventually (h2.and (h ε he))).exists
    linarith only [mul_le_mul_of_nonneg_left hn'.le hc,hg,hn,hn'']

end Support339
end

/-! ## Cover -/
section
open Finset
open scoped Classical
namespace Support339
noncomputable section
variable {p k : ℕ} [Fact p.Prime]
abbrev Words (k : ℕ) := Sym (Fin (k+1)) k
abbrev Keys (p k : ℕ) := Fin (k+1) → ZMod p
def hashW (g : Keys p k) (s : Words k) := ((s : Multiset (Fin (k+1))).map g).sum
lemma collision (s t : Words k) (h : s ≠ t) (hp : k < p) :
    #{g : Keys p k | hashW g s = hashW g t} * p ≤ Fintype.card (Keys p k) := by
  have diff : ∃ i, (s : Multiset (Fin (k+1))).count i ≠ (t : Multiset (Fin (k+1))).count i := by
    by_contra! e
    exact h (Sym.ext (Multiset.ext.mpr e))
  obtain ⟨i,hi⟩ := diff
  have neq : (((s : Multiset (Fin (k+1))).count i : ℕ) : ZMod p) ≠ ((t : Multiset (Fin (k+1))).count i : ℕ) := by
    intro e
    apply hi
    have aux (w : Words k) : (w : Multiset (Fin (k+1))).count i < p :=
      (Multiset.count_le_card _ _).trans_lt (by rw [Sym.card_coe]; exact hp)
    simpa only [ZMod.val_natCast_of_lt (aux s),ZMod.val_natCast_of_lt (aux t)] using congrArg ZMod.val e
  let bump (b : ZMod p) (j : Fin (k+1)) := if j = i then b else 0
  have shift (g : Keys p k) (b : ZMod p) (w : Words k) :
      hashW (g+bump b) w = hashW g w + ((w : Multiset (Fin (k+1))).count i : ZMod p)*b := by
    unfold hashW
    simp only [Pi.add_def,Multiset.sum_map_add]
    rw [Multiset.sum_map_eq_nsmul_single (f:=bump b) i (by intro j hj _; simp [bump,hj])]
    simp [bump,nsmul_eq_mul]
  let C := univ.filter (fun g : Keys p k => hashW g s = hashW g t)
  suffices #(C ×ˢ (univ : Finset (ZMod p))) ≤ #(univ : Finset (Keys p k)) by
    simpa [C,ZMod.card] using this
  apply card_le_card_of_injOn (fun x => x.1 + bump x.2) (fun _ _ => mem_univ _)
  rintro ⟨g,b⟩ hg ⟨f,c⟩ hf (e : g + bump b = f + bump c)
  have hs := (mem_filter.mp (mem_product.mp hg).1).2
  have ht := (mem_filter.mp (mem_product.mp hf).1).2
  change hashW g s = hashW g t at hs
  change hashW f s = hashW f t at ht
  have ee := congrArg (fun u => hashW u s - hashW u t) e
  rw [shift,shift,shift,shift,hs,ht,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,
    ← sub_mul,← sub_mul] at ee
  have eb := mul_left_cancel₀ (sub_ne_zero.mpr neq) ee
  subst c
  exact Prod.ext (add_right_cancel e) rfl

def energyW {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) :=
  ∑ s, ∑ t, if f s = f t then 1 else (0:ℕ)
lemma image_energy {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) :
    Fintype.card α ^ 2 ≤ #(univ.image f) * energyW f := by
  let D := univ.image f
  let c (y : β) := #{x | f x = y}
  have h (g : β → ℕ) : ∑ y ∈ D, c y * g y = ∑ x, g (f x) := by
    rw [← sum_fiberwise_of_maps_to (g:=f) (t:=D) (fun i hi => mem_image_of_mem f hi) (fun i => g (f i))]
    apply sum_congr rfl
    intro y _
    rw [sum_congr rfl (g:=fun _ => g y) (f:=fun i => g (f i)) (by intro x hx; rw [(mem_filter.mp hx).2])]
    simp [c]
  have hc := h (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,smul_eq_mul] at hc
  have he : ∑ y ∈ D, c y ^ 2 = energyW f := by
    simp only [sq]
    rw [h c]
    simp [energyW,c,eq_comm]
  have cs := sum_mul_sq_le_sq_mul_sq D (fun _ => 1) c
  simpa [he,hc,D] using cs
lemma half (hp : k < p) (hm : p ≤ Nat.centralBinom k) :
    ∃ g : Keys p k, p ≤ 2 * #(univ.image (hashW g)) := by
  let m := Fintype.card (Words k)
  let q := Fintype.card (Keys p k)
  have pm : p ≤ m := by
    unfold m Words
    rw [Sym.card_sym_eq_choose,Fintype.card_fin,show k+1+k-1 = 2*k by omega]
    exact hm
  have avg : ∑ g : Keys p k, energyW (hashW g) * p ≤ ∑ _g : Keys p k, 2*m^2 := by
    simp only [energyW,sum_mul]
    rw [sum_comm]
    calc
      _ ≤ ∑ _s : Words k, (q*m+q*p) := by
        apply sum_le_sum
        intro s _
        rw [sum_comm]
        calc
          _ ≤ ∑ t : Words k, (q + if s=t then q*p else 0) := by
            apply sum_le_sum
            intro t _
            rw [← sum_mul,sum_boole,Nat.cast_id]
            by_cases h : s=t
            · subst t
              simp [q]
            · rw [ite_eq_right h,add_zero]
              exact collision s t h hp
          _ = _ := by simp [sum_add_distrib,m,mul_comm]
      _ ≤ _ := by
        simp only [sum_const,smul_eq_mul,card_univ]
        change m*(q*m+q*p) ≤ q*(2*m^2)
        nlinarith only [Nat.mul_le_mul_left (m*q) pm]
  obtain ⟨g,_,eg⟩ := exists_le_of_sum_le univ_nonempty avg
  refine ⟨g,le_of_mul_le_mul_right ?_ (show 0 < m^2 from pow_pos (by omega) _)⟩
  calc
    p*m^2 ≤ p*(#(univ.image (hashW g))*energyW (hashW g)) := Nat.mul_le_mul_left _ (image_energy _)
    _ = #(univ.image (hashW g))*(energyW (hashW g)*p) := by ring
    _ ≤ #(univ.image (hashW g))*(2*m^2) := Nat.mul_le_mul_left _ eg
    _ = _ := by ring

def can (p : ℕ) (G : Finset ℕ) (d : ℕ) (z : ZMod p) : Prop :=
  ∃ s : Multiset ℕ, (∀ a ∈ s, a ∈ G) ∧ s.card ≤ d ∧ (s.sum : ZMod p) = z

lemma boost (D : Finset (ZMod p)) :
    ∃ b : ZMod p, p * #((D ∪ D.image (· + b))ᶜ) ≤ #Dᶜ ^ 2 := by
  let E := fun b : ZMod p => (D ∪ D.image (· + b))ᶜ
  have aux : #(univ.sigma E) ≤ #(Dᶜ ×ˢ Dᶜ) := by
    apply card_le_card_of_injOn (fun x : Σ _ : ZMod p, ZMod p => (x.2,x.2-x.1))
    · rintro ⟨b,z⟩ h
      have e : z ∉ D ∪ D.image (· + b) := mem_compl.mp (mem_sigma.mp h).2
      refine mem_product.mpr ⟨mem_compl.mpr (fun hz => e (mem_union_left _ hz)),mem_compl.mpr ?_⟩
      intro hz
      exact e (mem_union_right _ (mem_image.mpr ⟨z-b,hz,sub_add_cancel _ _⟩))
    · rintro ⟨b,z⟩ _ ⟨c,w⟩ _ e
      change (z,z-b) = (w,w-c) at e
      obtain ⟨rfl,h⟩ := Prod.mk.inj e
      rw [sub_right_inj.mp h]
  rw [card_sigma,card_product,← sq] at aux
  have av : ∑ b, p * #(E b) ≤ ∑ _b : ZMod p, #Dᶜ ^ 2 := by
    rw [← mul_sum,sum_const,card_univ,ZMod.card,smul_eq_mul]
    exact Nat.mul_le_mul_left _ aux
  obtain ⟨b,_,h⟩ := exists_le_of_sum_le univ_nonempty av
  exact ⟨b,h⟩

lemma iterateCover (D : Finset (ZMod p)) (G : Finset ℕ) (d l : ℕ)
    (hD : ∀ z ∈ D, can p G d z) (hb : #Dᶜ * 2^(2^l) ≤ p) :
    ∃ G' : Finset ℕ, #G' ≤ #G+1 ∧ ∃ D' : Finset (ZMod p),
    (∀ z ∈ D', can p G' (d+1) z) ∧ #D'ᶜ * 2^(2^(l+1)) ≤ p := by
  obtain ⟨b,h⟩ := boost D
  refine ⟨insert b.val G,card_insert_le _ _,D ∪ D.image (· + b),?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨s,hs,hh,e⟩ := hD z h
      exact ⟨s,fun x hx => mem_insert_of_mem (hs x hx),by omega,e⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨s,hs,hh,e⟩ := hD y hy
      refine ⟨b.val ::ₘ s,?_,by simpa using hh,?_⟩
      · simp only [Multiset.mem_cons]
        rintro x (rfl|hx)
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hs x hx)
      · rw [Multiset.sum_cons,Nat.cast_add,ZMod.natCast_zmod_val,e,add_comm]
  · rw [pow_succ (2:ℕ) l,pow_mul]
    apply le_of_mul_le_mul_left _ (Nat.Prime.pos (Fact.out : Nat.Prime p))
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans (by rw [← mul_pow,← sq]; exact Nat.pow_le_pow_left hb 2)

theorem cyclic_cover (hp : k < p) (hm : p ≤ Nat.centralBinom k) (l : ℕ) (hl : p < 2^(2^l)) :
    ∃ G : Finset ℕ, #G ≤ k+1+l ∧ ∀ z : ZMod p, can p G (k+l) z := by
  obtain ⟨g,hg⟩ := half hp hm
  have it (j : ℕ) : ∃ G : Finset ℕ, #G ≤ k+1+j ∧ ∃ D : Finset (ZMod p),
      (∀ z ∈ D, can p G (k+j) z) ∧ #Dᶜ * 2^(2^j) ≤ p := by
    induction j with
    | zero =>
      refine ⟨univ.image (fun i => (g i).val),card_image_le.trans (by simp),univ.image (hashW g),?_,?_⟩
      · intro z hz
        obtain ⟨w,_,rfl⟩ := mem_image.mp hz
        refine ⟨(w : Multiset (Fin (k+1))).map (fun i => (g i).val),?_,by simp,?_⟩
        · intro a ha
          obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
          exact mem_image_of_mem _ (mem_univ _)
        · simp [hashW,Multiset.map_map]
      · rw [Finset.card_compl,ZMod.card,pow_zero,pow_one]; omega
    | succ j ih =>
      obtain ⟨G,hs,D,hd,hb⟩ := ih
      obtain ⟨G',hs',e⟩ := iterateCover D G (k+j) j hd hb
      exact ⟨G',by omega,e⟩
  obtain ⟨G,hs,D,hd,hb⟩ := it l
  refine ⟨G,hs,fun z => hd z ?_⟩
  by_contra h
  have hh := Nat.mul_le_mul_right (2^(2^l)) (show 1 ≤ #Dᶜ from card_pos.mpr ⟨z,mem_compl.mpr h⟩)
  omega
end
end Support339

end

/-! ## Bases -/
section
open Filter Finset Topology
open scoped Classical
namespace Support339
def basis (A : Set ℕ) (r : ℕ) := ∀ᶠ n in atTop, ∃ s, rep A r n s
def exactOrder (A : Set ℕ) (r : ℕ) := basis A r ∧ ∀ j < r, ¬ basis A j
def periodic (p : ℕ) (G : Finset ℕ) : Set ℕ := {x | x ∈ G ∨ p ∣ x}
def covers (p : ℕ) (G : Finset ℕ) (d : ℕ) := ∀ n : ℕ, can p G d n
variable {p m r d : ℕ} {G : Finset ℕ}

lemma useCover (h : covers p G d) : basis (periodic p G) (d+1) := by
  filter_upwards [eventually_ge_atTop (d * G.sup id)] with n hn
  obtain ⟨s,hs,hc,he⟩ := h n
  have le : s.sum ≤ n := by
    apply (Multiset.sum_le_card_nsmul s (G.sup id) (fun x hx => le_sup (f:=id) (hs x hx))).trans
    rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hc).trans hn
  have dv := (Nat.modEq_iff_dvd' le).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
  refine ⟨(n-s.sum) ::ₘ (s + Multiset.replicate (d-s.card) 0),?_,?_,?_⟩
  · intro a ha
    simp only [Multiset.mem_cons,Multiset.mem_add,Multiset.mem_replicate] at ha
    rcases ha with rfl|ha|⟨_,rfl⟩
    · exact Or.inr dv
    · exact Or.inl (hs a ha)
    · exact Or.inr (dvd_zero _)
  · rw [Multiset.card_cons,Multiset.card_add,Multiset.card_replicate]; omega
  · simp [Nat.sub_add_cancel le]

lemma needCover (hp : 0 < p) (hb : basis (periodic p G) r) (n : ℕ) :
    ∃ s : Multiset ℕ, (∀ a ∈ s, a ∈ G) ∧ s.card < r ∧ s.sum ≡ n [MOD p] := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let L := N + r * G.sup id + 1
  have big := Nat.le_mul_of_pos_left L hp
  obtain ⟨s,hs,hc,he⟩ := hN (p*L+n) (by unfold L at *; omega)
  let t := s.filter (· ∈ G)
  let u := s.filter (fun a => a ∉ G)
  have eq : t + u = s := Multiset.filter_add_not _ _
  have ud : p ∣ u.sum := Multiset.dvd_sum (fun a ha =>
    (show a ∈ G ∨ p ∣ a from hs a (Multiset.mem_filter.mp ha).1).resolve_left (Multiset.mem_filter.mp ha).2)
  have ht : ∀ a ∈ t, a ∈ G := fun _ ha => (Multiset.mem_filter.mp ha).2
  have co := congrArg Multiset.card eq
  have su := congrArg Multiset.sum eq
  rw [Multiset.card_add,hc] at co
  rw [Multiset.sum_add,he] at su
  refine ⟨t,ht,?_,?_⟩
  · by_contra! h
    have e : u = 0 := Multiset.card_eq_zero.mp (by omega)
    have b := Multiset.sum_le_card_nsmul t (G.sup id) (fun a ha => le_sup (f:=id) (ht a ha))
    rw [smul_eq_mul,show t.card = r by omega] at b
    rw [e,Multiset.sum_zero] at su
    unfold L at *
    omega
  · apply Nat.ModEq.add_left_cancel (show u.sum ≡ p*L [MOD p] from
      (Nat.modEq_zero_iff_dvd.mpr ud).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm)
    rw [add_comm u.sum,su]

def lifted (m : ℕ) (G : Finset ℕ) := insert 1 (G.image (m*·))
lemma liftUpper (hm : 0 < m) (h : covers p G d) : covers (m*p) (lifted m G) (d+m-1) := by
  intro n
  obtain ⟨s,hs,hc,he⟩ := h (n/m)
  refine ⟨Multiset.replicate (n%m) 1 + s.map (m*·),?_,?_,?_⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha|ha
    · rw [(Multiset.mem_replicate.mp ha).2]; exact mem_insert_self _ _
    · obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      exact mem_insert_of_mem (mem_image_of_mem _ (hs b hb))
  · rw [Multiset.card_add,Multiset.card_replicate,Multiset.card_map]
    have := Nat.mod_lt n hm
    omega
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    have e := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).mul_left' m
    have eq : (s.map (m*·)).sum = m*s.sum := by simpa using (Multiset.sum_map_mul_left (s:=s) (a:=m) (f:=id))
    rw [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one,eq]
    exact (e.add_left (n%m)).trans (by rw [Nat.mod_add_div])

lemma unlift (m : ℕ) (s : Multiset ℕ) (hs : ∀ a ∈ s, a ∈ lifted m G) :
    ∃ (j : ℕ) (t : Multiset ℕ), (∀ a ∈ t, a ∈ G) ∧ t.card + j = s.card ∧ j+m*t.sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @cons a s ih =>
    obtain ⟨j,t,ht,hc,he⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    rw [Multiset.card_cons,Multiset.sum_cons]
    rcases mem_insert.mp (hs a (Multiset.mem_cons_self _ _)) with rfl|h
    · exact ⟨j+1,t,ht,by omega,by omega⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      refine ⟨j,b ::ₘ t,?_,by rw [Multiset.card_cons]; omega,?_⟩
      · simpa using And.intro hb ht
      · rw [Multiset.sum_cons,mul_add]; omega

lemma exactLift (hp : 0 < p) (hm : 0 < m) (h : covers p G d)
    (oneG : 1 ∈ G) (minimal : ∀ i, covers p G i → d ≤ i) :
    exactOrder (periodic (m*p) (lifted m G)) (d+m) := by
  refine ⟨by simpa [Nat.sub_add_cancel (show 1 ≤ d+m by omega)] using useCover (liftUpper hm h),?_⟩
  intro r hr hb
  suffices covers p G (d-1) ∧ 0 < d by have := minimal _ this.1; omega
  have aux (n : ℕ) : ∃ t : Multiset ℕ, (∀ a ∈ t, a ∈ G) ∧ t.card < d ∧ t.sum ≡ n [MOD p] := by
    obtain ⟨s,hs,hc,he⟩ := needCover (Nat.mul_pos hm hp) hb (m-1+m*n)
    obtain ⟨j,t,ht,hj,eq⟩ := unlift m s hs
    rw [← eq] at he
    have em := he.of_dvd (dvd_mul_right m p)
    have em' : j % m = m-1 := by
      simpa [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show m-1 < m by omega)] using em
    have jl := Nat.mod_le j m
    have dec := Nat.mod_add_div j m
    rw [em'] at dec
    have je := Nat.le_mul_of_pos_left (j/m) hm
    refine ⟨Multiset.replicate (j/m) 1 + t,?_,?_,?_⟩
    · intro a ha
      rcases Multiset.mem_add.mp ha with h'|h'
      · rw [(Multiset.mem_replicate.mp h').2]; exact oneG
      · exact ht a h'
    · rw [Multiset.card_add,Multiset.card_replicate]; omega
    · rw [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one]
      rw [← dec,add_assoc,← mul_add] at he
      exact Nat.ModEq.mul_left_cancel' hm.ne' (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he)
  exact ⟨fun n => by
    obtain ⟨t,ht,hh,e⟩ := aux n
    exact ⟨t,ht,by omega,(ZMod.natCast_eq_natCast_iff _ _ _).mpr e⟩,
    by obtain ⟨t,_,h',_⟩ := aux 0; omega⟩

lemma periodicCount (hp : 0 < p) (G : Finset ℕ) (r N : ℕ) :
    #(distinct (periodic p G) r N) ≤ 2^#G * (N/p+1) := by
  let f (x : Finset ℕ × ℕ) := x.1.val.sum + p*x.2
  have sub : distinct (periodic p G) r N ⊆ (G.powerset ×ˢ range (N/p+1)).image f := by
    intro n hn
    obtain ⟨ln,s,hs,_,he⟩ := mem_filter.mp hn
    rw [mem_range] at ln
    have su := congrArg (fun u : Finset ℕ => u.val.sum) (sdiff_union_inter s G)
    rw [Finset.sum_val,sum_union (disjoint_sdiff_inter _ _),← Finset.sum_val,← Finset.sum_val,he] at su
    have dv : p ∣ (s \ G).val.sum := by
      apply Multiset.dvd_sum
      intro a ha
      obtain ⟨hx,hy⟩ := mem_sdiff.mp (show a ∈ s \ G from ha)
      exact (show a ∈ G ∨ p ∣ a from hs a hx).resolve_left hy
    obtain ⟨b,hb⟩ := dv
    rw [hb] at su
    exact mem_image.mpr ⟨(s ∩ G,b),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by change b * p ≤ N; rw [mul_comm]; omega)))⟩,
      (Nat.add_comm _ _).trans su⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

noncomputable def density (A : Set ℕ) (r : ℕ) := liminf (freq (distinct A r)) atTop
noncomputable def c (r : ℕ) := sInf {x | ∃ A, exactOrder A r ∧ density A r = x}
lemma density_nonneg (A : Set ℕ) (r : ℕ) : 0 ≤ density A r :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun n => (freq_bounds (S:=distinct A r) (fun _ => filter_subset _ _) n).2))
    (Eventually.of_forall fun n => (freq_bounds (S:=distinct A r) (fun _ => filter_subset _ _) n).1)

lemma periodicBound (hp : 0 < p) (G : Finset ℕ) (r : ℕ) :
    density (periodic p G) r ≤ (2:ℝ)^#G/p := by
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^#G/p + (2:ℝ)^#G/n) atTop (𝓝 ((2:ℝ)^#G/p)) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ)^#G/p)).add (tendsto_const_div_atTop_nhds_zero_nat ((2:ℝ)^#G))
  by_contra! bad
  obtain ⟨b,hb,hh⟩ := exists_between bad
  have hx := eventually_lt_of_lt_liminf hh (isBoundedUnder_of_eventually_ge (a:=0)
    (Eventually.of_forall fun n => by unfold freq; positivity))
  obtain ⟨n,hn,he,hd⟩ := ((eventually_gt_atTop (0:ℕ)).and ((ht.eventually (gt_mem_nhds hb)).and hx)).exists
  apply hd.not_ge
  apply le_trans _ (le_of_lt he)
  unfold freq
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
    ← sub_le_iff_le_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (p:ℝ))]
  have aux : #(distinct (periodic p G) r n) * p ≤ 2^#G * n + 2^#G * p := by
    apply (Nat.mul_le_mul_right p (periodicCount hp G r n)).trans
    nlinarith only [Nat.mul_le_mul_left (2^#G) (Nat.div_mul_le_self n p)]
  rw [sub_mul]
  exact sub_le_iff_le_add.mpr (by exact_mod_cast aux)

lemma exact_candidate (hp : 0 < p) (hc : covers p G d) (hd : d < r) :
    ∃ A, exactOrder A r ∧ density A r ≤ (2:ℝ) ^ (#G+2) / p := by
  let J := insert 1 G
  have ex : ∃ i, covers p J i := by
    refine ⟨d,fun n => ?_⟩
    obtain ⟨s,hs,hk,he⟩ := hc n
    exact ⟨s,fun x hx => mem_insert_of_mem (hs x hx),hk,he⟩
  let e := Nat.find ex
  have ed : e ≤ d := by
    apply Nat.find_min'
    intro n
    obtain ⟨s,hs,hk,he⟩ := hc n
    exact ⟨s,fun x hx => mem_insert_of_mem (hs x hx),hk,he⟩
  let m := r-e
  have hm : 0 < m := by unfold m; omega
  have b := exactLift hp hm (Nat.find_spec ex) (mem_insert_self _ _) (fun _ hi => Nat.find_min' ex hi)
  rw [show Nat.find ex + m = r by change e + (r-e) = r; omega] at b
  refine ⟨_,b,(periodicBound (Nat.mul_pos hm hp) _ _).trans ?_⟩
  have j : #(lifted m J) ≤ #G+2 := (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans (card_insert_le _ _)))
  apply div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) j) (by positivity)
  exact_mod_cast Nat.le_mul_of_pos_left p hm

lemma upper_c {A : Set ℕ} (h : exactOrder A r) :
    c r ≤ density A r :=
  csInf_le ⟨0,by rintro _ ⟨B,_,rfl⟩; exact density_nonneg _ _⟩ ⟨A,h,rfl⟩

end Support339
end

/-! ## Factorial -/
section
open Finset Filter Topology
open scoped Classical
namespace Support339

/-- The two proofs count exactly the same ordinary and restricted sumsets. -/
lemma cut_zero (A : Set ℕ) (r N : ℕ) : Averaged339.cut A 0 r N = ordinary A r N := by
  ext n
  unfold Averaged339.cut ordinary
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s,l,_,hl,hc,ht,he⟩
    have := card_eq_zero.mp hc
    subst s
    refine ⟨(l:Multiset ℕ),fun x hx => hl x hx,by simpa using ht,?_⟩
    simpa using he
  · rintro ⟨s,hs,hc,he⟩
    exact ⟨∅,s.toList,by simp,fun x hx => hs x (Multiset.mem_toList.mp hx),rfl,
      by simpa using hc,by simpa using he⟩

lemma cut_full (A : Set ℕ) (r N : ℕ) : Averaged339.cut A r 0 N = distinct A r N := by
  ext n
  unfold Averaged339.cut distinct
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s,l,hs,_,hc,ht,he⟩
    have := List.length_eq_zero_iff.mp ht
    subst l
    exact ⟨s,hs,hc,by simpa [Finset.sum_val] using he⟩
  · rintro ⟨s,hs,hc,he⟩
    exact ⟨s,[],hs,by simp,hc,rfl,by simpa [Finset.sum_val] using he⟩

theorem factorial_bound (A : Set ℕ) (hi : A.Infinite) (r : ℕ) (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (#(ordinary A r N):ℝ) ≤
      ((r.factorial : ℝ)+ε) * #(distinct A r N) := by
  simpa only [cut_zero,cut_full] using Averaged339.factorial_comparison A hi r ε hp


theorem factorial_densities (A : Set ℕ) (hi : A.Infinite) (r : ℕ) :
    liminf (freq (ordinary A r)) atTop ≤ r.factorial * liminf (freq (distinct A r)) atTop ∧
    limsup (freq (ordinary A r)) atTop ≤ r.factorial * limsup (freq (distinct A r)) atTop := by
  refine transfer _ _ _ (by positivity) (freq_bounds (fun _ => filter_subset _ _))
    (freq_bounds (fun _ => filter_subset _ _)) ?_
  intro ε he
  filter_upwards [factorial_bound A hi r ε he] with N hn
  have h := div_le_div_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) N)
  rw [mul_div_assoc,add_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right he.le (freq_bounds (S:=distinct A r) (fun _ => filter_subset _ _) N).2))

lemma factorial_basis_mul {r : ℕ} {A : Set ℕ} (h : basis A r) :
    1 ≤ (r.factorial : ℝ) * density A r := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  have hi : A.Infinite := by
    intro fin
    obtain ⟨m,hm⟩ := fin.bddAbove
    obtain ⟨s,hs,hc,he⟩ := hK (K + r*m+1) (by omega)
    have e := Multiset.sum_le_card_nsmul s m (fun x hx => hm (hs x hx))
    rw [smul_eq_mul,hc,he] at e
    omega
  refine le_trans ?_ (factorial_densities A hi r).1
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun n =>
    (freq_bounds (S:=ordinary A r) (fun _ => filter_subset _ _) n).2))
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ)).eventually (gt_mem_nhds (sub_pos.mpr hb))] with N hn ht
  have sub : Ico K N ⊆ ordinary A r N := fun x hx =>
    mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hx).2,hK x (mem_Ico.mp hx).1⟩
  have sz := card_le_card sub
  rw [Nat.card_Ico] at sz
  have le : (N:ℝ) ≤ #(ordinary A r N) + (K:ℝ) := by exact_mod_cast (show N ≤ #(ordinary A r N) + K by omega)
  unfold freq
  rw [le_div_iff₀ (by positivity : (0:ℝ) < N)]
  have e := (div_lt_iff₀ (by positivity : (0:ℝ) < N)).mp ht
  linarith


theorem factorial_basis {r : ℕ} {A : Set ℕ} (h : basis A r) :
    1 / (r.factorial:ℝ) ≤ density A r := by
  have pos : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [div_le_iff₀ pos,mul_comm]
  exact factorial_basis_mul h

end Support339
end

/-! ## Rank -/
section
open Finset Filter Topology SimpleGraph
open scoped Classical Pointwise
namespace Support339
noncomputable section
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
def high (M : Finset I) (f : I → V) (l : I → ℤ) (U : Finset V) (i : I) :=
  M.filter fun j => f j ∈ U ∧ l i < l j
def fringe (M : Finset I) (f : I → V) (l : I → ℤ) (e : ℝ) (U : Finset V) :=
  M.filter fun i => f i ∈ U ∧ (#(high M f l U i):ℝ) < #U*e

lemma fringe_card (M : Finset I) (f : I → V) (l : I → ℤ) (e : ℝ) (he : 0 < e)
    (F : ℕ) (hf : ∀ i, #{j ∈ M | l j = l i} ≤ F) (P : Finpartition (univ : Finset V)) :
    (#(P.parts.biUnion (fringe M f l e)):ℝ) ≤ Fintype.card V * e + #P.parts * (F:ℝ) := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ U ∈ P.parts, ((#U:ℝ)*e + F) := by
      apply sum_le_sum
      intro U _
      rcases (fringe M f l e U).eq_empty_or_nonempty with h|h
      · rw [h,card_empty,Nat.cast_zero]; positivity
      obtain ⟨i,hi,hmin⟩ := exists_min_image _ l h
      have sub : fringe M f l e U ⊆ high M f l U i ∪ M.filter (fun j => l j = l i) := by
        intro j hj
        obtain ⟨a,b,_⟩ := mem_filter.mp hj
        rcases (hmin _ hj).eq_or_lt with h|h
        · exact mem_union_right _ (mem_filter.mpr ⟨a,h.symm⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨a,b,h⟩)
      have hh := (card_le_card sub).trans (card_union_le _ _)
      exact (Nat.cast_le.mpr hh).trans (by
        rw [Nat.cast_add]
        exact add_le_add (mem_filter.mp hi).2.2.le (Nat.cast_le.mpr (hf i)))
    _ = _ := by rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,P.sum_card_parts,card_univ,sum_const,nsmul_eq_mul]

lemma ordered_match (M : Finset I) (f g : I → V) (l : I → ℤ) (e : ℝ) (he : 0 < e)
    (F : ℕ) (hf : ∀ i, #{j ∈ M | l j = l i} ≤ F) (P : Finpartition (univ : Finset V))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : Set.InjOn f M) (h2 : Set.InjOn g M)
    (ord : ∀ i ∈ M, ∀ j ∈ M, G.Adj (f i) (g j) → l i ≤ l j)
    (red : ∀ i ∈ M, (G.regularityReduced P e (2*e)).Adj (f i) (g i)) :
    (#M:ℝ) ≤ 2*(Fintype.card V * e + #P.parts * (F:ℝ)) := by
  have sub : M ⊆ P.parts.biUnion (fringe M f l e) ∪ P.parts.biUnion (fringe M g (fun j => -l j) e) := by
    intro i hi
    obtain ⟨_,U,hU,W,hW,hu,hw,_,unif,den⟩ := red i hi
    by_cases a : (#(high M f l U i):ℝ) < #U*e
    · exact mem_union_left _ (mem_biUnion.mpr ⟨U,hU,mem_filter.mpr ⟨hi,hu,a⟩⟩)
    by_cases b : (#(high M g (fun j => -l j) W i):ℝ) < #W*e
    · exact mem_union_right _ (mem_biUnion.mpr ⟨W,hW,mem_filter.mpr ⟨hi,hw,b⟩⟩)
    let A := high M f l U i
    let B := high M g (fun j => -l j) W i
    have sa : A.image f ⊆ U := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hj).2.1
    have sb : B.image g ⊆ W := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hj).2.1
    have emp : G.interedges (A.image f) (B.image g) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v⟩ huv
      obtain ⟨h₁,h₂,had⟩ := G.mk_mem_interedges_iff.mp huv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h₁
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h₂
      obtain ⟨jm,_,jl⟩ := mem_filter.mp hj
      obtain ⟨km,_,kl⟩ := mem_filter.mp hk
      exact (not_lt_of_ge (ord _ jm _ km had)) ((neg_lt_neg_iff.mp kl).trans jl)
    have no := (abs_lt.mp (unif sa sb
      (by rw [card_image_of_injOn (h1.mono (show (↑A : Set I) ⊆ ↑M from fun _ h => (mem_filter.mp h).1))]; exact le_of_not_gt a)
      (by rw [card_image_of_injOn (h2.mono (show (↑B : Set I) ⊆ ↑M from fun _ h => (mem_filter.mp h).1))]; exact le_of_not_gt b))).1
    rw [edgeDensity_def,emp,card_empty,Nat.cast_zero,zero_div,Rat.cast_zero] at no
    linarith
  have hh := (card_le_card sub).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_add,two_mul]
  exact add_le_add (fringe_card M f l e he F hf P)
    (fringe_card M g _ e he F (by simpa using hf) P)

def err (L : ℕ) : ℝ := 1/(100*(L:ℝ)^2)
def start (L : ℕ) := ⌈4 / err L⌉₊
def blocks (L : ℕ) := SzemerediRegularity.bound (err L/8) (start L)
def cost (L : ℕ) := (blocks L+1)*(100*L^2)

lemma many_ties [Nonempty V] (S : Finset I) (f g : I → V) (l x : I → ℤ)
    (X : Finset ℤ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (n L : ℕ) (hL : 0 < L) (hn : 0 < n) (sn : #S = n*n)
    (size : Fintype.card V ≤ L*n) (large : start L ≤ Fintype.card V)
    (nx : #X ≤ L*n) (xc : ∀ i ∈ S, x i ∈ X)
    (adj : ∀ i ∈ S, G.Adj (f i) (g i))
    (inj : Set.InjOn (fun i => (f i,g i)) S)
    (left : ∀ i ∈ S, ∀ j ∈ S, x i = x j → f i = f j → i = j)
    (right : ∀ i ∈ S, ∀ j ∈ S, x i = x j → g i = g j → i = j)
    (ord : ∀ i ∈ S, ∀ j ∈ S, x i = x j → G.Adj (f i) (g j) → l i ≤ l j) :
    ∃ a ∈ X, ∃ i, n / cost L < #{j ∈ S | x j = a ∧ l j = l i} := by
  by_contra! no
  let e := err L
  have he : 0 < e := by unfold e err; positivity
  obtain ⟨P,hP,hlo,hhi,hu⟩ := szemeredi_regularity G (show 0 < e/8 by positivity) large
  have cut := regularityReduced_edges_card_aux he hP hu
    ((Nat.le_ceil (4/e)).trans (Nat.cast_le.mpr hlo))
  let H := G.regularityReduced P (e/8) (e/4)
  let R := S.filter (fun i => H.Adj (f i) (g i))
  let B := S.filter (fun i => ¬H.Adj (f i) (g i))
  have bad : (#B:ℝ) < 2*e*(Fintype.card V:ℝ)^2 := by
    have bound : #B ≤ #{w : V × V | G.Adj w.1 w.2 ∧ ¬H.Adj w.1 w.2} := by
      apply card_le_card_of_injOn (fun i => (f i,g i)) _ (inj.mono (fun i hi => (mem_filter.mp hi).1))
      intro i hi
      obtain ⟨s,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,adj i s,b⟩
    apply (Nat.cast_le.mpr bound).trans_lt
    have sub : ({w : V × V | H.Adj w.1 w.2} : Finset (V × V)) ⊆ ({w : V × V | G.Adj w.1 w.2} : Finset (V × V)) := by
      intro w hw
      have wh : H.Adj w.1 w.2 := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _,wh.1⟩
    rw [filter_and_not,cast_card_sdiff sub]
    have cg : #{w : V × V | G.Adj w.1 w.2} = 2 * #G.edgeFinset := (two_mul_card_edgeFinset G).symm
    have ch : #{w : V × V | H.Adj w.1 w.2} = 2 * #H.edgeFinset := (two_mul_card_edgeFinset H).symm
    rw [cg,ch,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← mul_sub,← Nat.cast_pow]
    exact cut
  let F := n / cost L
  have good : (#R:ℝ) ≤ #X * (2*((Fintype.card V:ℝ)*(e/8) + #P.parts*(F:ℝ))) := by
    have eq := sum_card_fiberwise_eq_card_filter R X x
    rw [filter_true_of_mem (fun i hi => xc i (mem_filter.mp hi).1)] at eq
    rw [← eq,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a ha
    let M := R.filter fun i => x i = a
    have h (i) (hi : i ∈ M) : i ∈ S ∧ x i = a ∧ H.Adj (f i) (g i) := by
      obtain ⟨r,t⟩ := mem_filter.mp hi
      exact ⟨(mem_filter.mp r).1,t,(mem_filter.mp r).2⟩
    have mf (i) : #{j ∈ M | l j = l i} ≤ F := by
      apply le_trans _ (no a ha i)
      apply card_le_card
      intro j hj
      obtain ⟨u,v⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨(h j u).1,(h j u).2.1,v⟩
    refine ordered_match M f g l (e/8) (by positivity) F mf P G ?_ ?_ ?_ ?_
    · exact fun i u j v => left i (h i u).1 j (h j v).1 ((h i u).2.1.trans (h j v).2.1.symm)
    · exact fun i u j v => right i (h i u).1 j (h j v).1 ((h i u).2.1.trans (h j v).2.1.symm)
    · exact fun i u j v => ord i (h i u).1 j (h j v).1 ((h i u).2.1.trans (h j v).2.1.symm)
    · rw [show 2*(e/8)=e/4 by ring]
      exact fun i hi => (h i hi).2.2
  have ft : (#P.parts:ℝ)*F ≤ (n:ℝ)*e := by
    unfold e err
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ)<100*(L:ℝ)^2)]
    have h1 : #P.parts ≤ blocks L := hhi
    have h2 := Nat.div_mul_le_self n (cost L)
    have h3 : #P.parts * F * (100*L^2) ≤ n := by
      rw [mul_comm (#P.parts),mul_assoc]
      apply le_trans _ h2
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega : #P.parts ≤ blocks L+1))
    exact_mod_cast h3
  have v : (Fintype.card V:ℝ) ≤ (L:ℝ)*n := by exact_mod_cast size
  have u : (#X:ℝ) ≤ (L:ℝ)*n := by exact_mod_cast nx
  have l1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have ne : (n:ℝ)*e ≤ (L:ℝ)*n*e := by nlinarith only [mul_le_mul_of_nonneg_right l1 (show 0 ≤ (n:ℝ)*e by positivity)]
  have gg : (#R:ℝ) ≤ (L:ℝ)*n*(2*((L:ℝ)*n*(e/8)+L*n*e)) := by
    have fc := ft.trans ne
    exact good.trans (mul_le_mul u (by gcongr) (by positivity) (by positivity))
  have bb := bad.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v 2) (by positivity))
  have both : (#R:ℝ) + #B = n*(n:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=S) (fun i => H.Adj (f i) (g i))).trans sn
  have eq : (100:ℝ)*L^2*e = 1 := by unfold e err; field_simp
  have pos : 0 < (n:ℝ)^2 := by positivity
  nlinarith only [gg,bb,both,congrArg (fun x : ℝ => x*(n:ℝ)^2) eq,pos]
end
end Support339

end

/-! ## Peaks -/
section
open Finset Filter Topology SimpleGraph
open scoped Classical Pointwise
namespace Support339
noncomputable section

lemma ties (T : Finset ℕ) (l : ℕ → ℤ)
    (peak : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u+w = v+v → l u ≤ l v)
    (K : ℕ) (h : #(T+T) ≤ K*#T) (hn : 0 < #T)
    (hs : start (K^2+K+1) ≤ #T) :
    ∃ z, #T < #{t ∈ T | l t = z} * cost (K^2+K+1) := by
  let L := K^2+K+1
  let Y := T.image (Nat.castAddMonoidHom ℤ)
  have size : #Y = #T := card_image_of_injective _ (show Function.Injective (Nat.castAddMonoidHom ℤ) from fun _ _ e => Int.ofNat_inj.mp e)
  have b : #(Y-Y) ≤ L * #T := by
    have ru := ruzsa_triangle_inequality_sub_add_add Y Y Y
    have ys : #(Y+Y) ≤ K*#T := by
      unfold Y
      rw [← image_add]
      exact card_image_le.trans h
    rw [size] at ru
    apply le_of_mul_le_mul_right _ hn
    exact ru.trans ((Nat.mul_le_mul ys ys).trans (by unfold L; nlinarith [Nat.zero_le (K*#T*#T)]))
  let I := ↥T × ↥T
  let V := ↥T ⊕ ↥(T+T)
  have : Nonempty V := by
    obtain ⟨t,ht⟩ := card_pos.mp hn
    exact ⟨Sum.inl ⟨t,ht⟩⟩
  let f (i : I) : V := Sum.inl i.1
  let g (i : I) : V := Sum.inr ⟨i.1.val+i.2.val,add_mem_add i.1.property i.2.property⟩
  let x (i : I) := (i.1.val:ℤ)-i.2.val
  let rel : V → V → Prop := fun a b => match a,b with
    | Sum.inl y,Sum.inr z => ∃ w ∈ T, y.val + w = z.val
    | _,_ => False
  let G := fromRel rel
  have edge (i j : I) : G.Adj (f i) (g j) ↔ ∃ w ∈ T, i.1.val+w=j.1.val+j.2.val := by
    simp [G,fromRel_adj,rel,f,g]
  have inj1 {i j : I} (e : f i = f j) : i.1.val = j.1.val := congrArg Subtype.val (Sum.inl.inj e)
  have inj2 {i j : I} (e : g i = g j) : i.1.val+i.2.val = j.1.val+j.2.val := congrArg Subtype.val (Sum.inr.inj e)
  have pair (i j : I) (a : i.1.val=j.1.val) (b : i.2.val=j.2.val) : i=j := Prod.ext (Subtype.ext a) (Subtype.ext b)
  have vc : Fintype.card V = #T + #(T+T) := by simp [V]
  have av : ∃ a ∈ Y-Y, ∃ i : I, #T / cost L < #{j : I | x j = a ∧ l j.2.val = l i.2.val} := by
    refine many_ties univ f g (fun i => l i.2.val) x (Y-Y) G #T L (by unfold L; omega) hn
      (by simp [I]) (by rw [vc]; unfold L; nlinarith [Nat.zero_le (K^2*#T)]) (by rw [vc]; exact hs.trans (Nat.le_add_right _ _)) b ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun i _ => sub_mem_sub (mem_image_of_mem _ i.1.property) (mem_image_of_mem _ i.2.property)
    · exact fun i _ => (edge i i).mpr ⟨_,i.2.property,rfl⟩
    · intro i _ j _ e
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      have a := inj1 e1
      have b' := inj2 e2
      exact pair _ _ a (by omega)
    · intro i _ j _ e h'
      have a := inj1 h'
      unfold x at e
      exact pair _ _ a (by omega)
    · intro i _ j _ e h'
      have a := inj2 h'
      unfold x at e
      exact pair _ _ (by omega) (by omega)
    · intro i _ j _ e h'
      obtain ⟨w,hw,ew⟩ := (edge i j).mp h'
      unfold x at e
      exact peak _ i.2.property _ j.2.property _ hw (by omega)
  obtain ⟨a,_,i,hi⟩ := av
  refine ⟨l i.2.val,(Nat.div_lt_iff_lt_mul (show 0 < cost L by unfold cost L; positivity)).mp (hi.trans_le ?_)⟩
  apply card_le_card_of_injOn (fun j : I => j.2.val)
  · exact fun j hj => mem_filter.mpr ⟨j.2.property,(mem_filter.mp hj).2.2⟩
  · intro j hj k hk eq
    have e := (mem_filter.mp hj).2.1.trans (mem_filter.mp hk).2.1.symm
    unfold x at e
    change j.2.val = k.2.val at eq
    exact pair _ _ (by omega) eq

def cap (s : Finset ℕ) := s.sup id
lemma weight_bound (s : Finset ℕ) : 2*W s.val < 3^(cap s+1) := by
  have hs : s ⊆ range (cap s+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have hh := sum_le_sum_of_subset (f:=fun i => (3:ℕ)^i) hs
  have he := geom_sum_mul_add (2:ℕ) (cap s+1)
  rw [W,Finset.sum_map_val]
  change (∑ i ∈ range (cap s+1), 3^i)*2+1 = 3^(cap s+1) at he
  omega

lemma cap_mem (s : Finset ℕ) (h : s.Nonempty) : cap s ∈ s := by
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup s h id
  exact (show s.sup id ∈ s by rw [he]; exact ha)

lemma cap_peak (s t : Finset ℕ) (h : s.Nonempty) (le : W s.val ≤ 2 * W t.val) :
    cap s ≤ cap t := by
  by_contra! bad
  have hl : 3^(cap t+1) ≤ W s.val := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 3) (show cap t+1 ≤ cap s from bad)).trans
    exact Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨cap s,cap_mem s h,rfl⟩)
  exact (weight_bound t).not_ge (hl.trans le)

theorem peak_bound (k K : ℕ) : ∃ B, ∀ (T : Finset ℕ) (S : ℕ → Finset ℕ) (a : ℕ),
    #(T+T) ≤ K*#T →
    (∀ t ∈ T, #(S t) = k ∧ (S t).val.sum + a = t) →
    (∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u+w=v+v → W (S u).val + W (S w).val ≤ 2*W (S v).val) →
    #T ≤ B := by
  induction k generalizing K with
  | zero =>
    refine ⟨1,fun T S a _ hs _ => ?_⟩
    have sub : T ⊆ {a} := by
      intro t ht
      obtain ⟨hc,he⟩ := hs t ht
      rw [card_eq_zero.mp hc] at he
      simpa using he.symm
    simpa using card_le_card sub
  | succ k ih =>
    let L := K^2+K+1
    obtain ⟨B,hB⟩ := ih (K*cost L)
    refine ⟨start L + B*cost L,fun T S a h hs wt => ?_⟩
    by_contra! big
    have hn (i) (hi : i ∈ T) : (S i).Nonempty := card_pos.mp (by rw [(hs i hi).1]; omega)
    let l (i : ℕ) := (cap (S i) : ℤ)
    have hpeak : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u+w=v+v → l u ≤ l v := by
      intro u hu v hv w hw e
      have e' := wt u hu v hv w hw e
      exact Int.ofNat_le.mpr (cap_peak _ _ (hn u hu) (by omega))
    obtain ⟨z,hz⟩ := ties T l hpeak K h (by omega) (show start L ≤ #T by omega)
    let U := T.filter fun t => l t = z
    change #T < #U * cost L at hz
    let b := z.toNat
    have mem (i) (hi : i ∈ U) : b ∈ S i := by
      have eq := (mem_filter.mp hi).2
      unfold b
      rw [← eq]
      exact cap_mem _ (hn _ (mem_filter.mp hi).1)
    let V (i) := (S i).erase b
    have eq (i) (hi : i ∈ U) : (S i).val = b ::ₘ (V i).val := by
      rw [← Finset.cons_val (show b ∉ V i from notMem_erase _ _)]
      exact congrArg Finset.val (by rw [cons_eq_insert]; exact (insert_erase (mem i hi)).symm)
    have ch : #(U+U) ≤ K*cost L * #U := by
      have sub : U ⊆ T := filter_subset _ _
      apply (card_le_card (add_subset_add sub sub)).trans
      exact h.trans ((Nat.mul_le_mul_left K hz.le).trans (by rw [mul_comm (#U),mul_assoc]))
    have size : #U ≤ B := by
      apply hB U V (b+a) ch
      · intro t ht
        obtain ⟨hc,he⟩ := hs t (mem_filter.mp ht).1
        rw [← Finset.card_val,eq t ht,Multiset.card_cons,Finset.card_val] at hc
        rw [eq t ht,Multiset.sum_cons] at he
        exact ⟨by omega,by omega⟩
      · intro u hu v hv w hw e
        have hh := wt u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 e
        rw [eq u hu,eq v hv,eq w hw] at hh
        simp only [W,Multiset.map_cons,Multiset.sum_cons] at hh
        unfold W
        omega
    have := Nat.mul_le_mul_right (cost L) size
    omega
end
end Support339

end

/-! ## Heavy -/
section
open Finset Filter Topology
open scoped Classical Pointwise
namespace Support339
noncomputable section

def heavy (n : ℕ) := univ.filter fun c : Composition n => 1 ∉ c.blocks
def lists (n : ℕ) := (heavy n).image Composition.blocks
lemma lists_card (n : ℕ) : #(lists n) = #(heavy n) :=
  card_image_of_injective _ (fun _ _ => Composition.ext)
lemma in_lists {n : ℕ} {s : List ℕ} : s ∈ lists n ↔ s.sum = n ∧ ∀ i ∈ s, 2 ≤ i := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    refine ⟨c.blocks_sum,fun i hi => ?_⟩
    have h1 := (mem_filter.mp hc).2
    have h2 := c.blocks_pos hi
    have : i ≠ 1 := fun e => h1 (e ▸ hi)
    omega
  · rintro ⟨e,h⟩
    let c : Composition n := ⟨s,fun {i} hi => by have := h i hi; omega,e⟩
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,fun h' => by have := h 1 h'; omega⟩,rfl⟩

def bump : List ℕ → List ℕ
  | [] => []
  | a::s => (a+1)::s
lemma recur (n : ℕ) : #(lists (n+2)) = #(lists n) + #(lists (n+1)) := by
  let A := (lists n).image (List.cons 2)
  let B := (lists (n+1)).image bump
  have eq : lists (n+2) = A ∪ B := by
    ext s
    rw [in_lists,mem_union]
    constructor
    · rintro ⟨e,h⟩
      cases s with
      | nil => simp at e
      | cons a s =>
        rw [List.sum_cons] at e
        have ha := h a (by simp)
        have hs : ∀ i ∈ s, 2 ≤ i := fun i hi => h i (by simp [hi])
        by_cases l : a=2
        · subst a
          exact Or.inl (mem_image.mpr ⟨s,in_lists.mpr ⟨by omega,hs⟩,rfl⟩)
        · refine Or.inr (mem_image.mpr ⟨(a-1)::s,in_lists.mpr ⟨by rw [List.sum_cons]; omega,?_⟩,by simp [bump,show a-1+1=a by omega]⟩)
          simpa using And.intro (show 2 ≤ a-1 by omega) hs
    · rintro (h|h)
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨e,l⟩ := in_lists.mp ht
        simp [e,add_comm]; exact l
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨e,l⟩ := in_lists.mp ht
        cases t with
        | nil => simp at e
        | cons a s =>
          rw [List.sum_cons] at e
          have ha := l a (by simp)
          have hs : ∀ i ∈ s, 2 ≤ i := fun i hi => l i (by simp [hi])
          simp [bump]; exact ⟨by omega,by omega,hs⟩
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro s sa sb
    obtain ⟨t,_,rfl⟩ := mem_image.mp sa
    obtain ⟨u,hu,e⟩ := mem_image.mp sb
    cases u with
    | nil => simp [bump] at e
    | cons a u =>
      have h := (in_lists.mp hu).2 a (by simp)
      simp [bump] at e; omega
  have inj : Function.Injective bump := by
    intro a b h
    cases a <;> cases b <;> simp_all [bump]
  rw [eq,card_union_of_disjoint dis]
  unfold A B
  rw [card_image_of_injective _ (by intro a b h; exact (List.cons.inj h).2),card_image_of_injective _ inj]

lemma heavy_card (n : ℕ) : #(heavy (n+1)) = Nat.fib n := by
  rw [← lists_card]
  have h0 : lists 0 = {[]} := by
    ext s
    rw [in_lists]
    cases s with
    | nil => simp
    | cons a t =>
      simp only [List.sum_cons,mem_singleton,List.cons_ne_nil,iff_false]
      rintro ⟨e,h⟩
      have := h a (by simp)
      omega
  have h1 : lists 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨e,h⟩ := in_lists.mp hs
    cases s with
    | nil => simp at e
    | cons a t =>
      rw [List.sum_cons] at e
      have := h a (by simp)
      omega
  induction n using Nat.twoStepInduction with
  | zero => simp [h1]
  | one => rw [show 1+1=0+2 by rfl,recur,h0,h1]; simp
  | more n ih jh => rw [recur (n+1),ih,jh,Nat.fib_add_two]

lemma prefixCount (A : Set ℕ) (a : ℕ) (ha : a ∈ A) {k r N : ℕ} (hk : k ≤ r)
    (T : Finset ℕ) (h : ∀ n ∈ T, n < N ∧ ∃ s, rep A k n s) :
    #T ≤ #(ordinary A r N) + r*a := by
  have sh : ordinary A r (N+r*a) ⊆ ordinary A r N ∪ Ico N (N+r*a) := by
    intro n hn
    obtain ⟨hn',hr⟩ := mem_filter.mp hn
    by_cases lt : n < N
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lt,hr⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,mem_range.mp hn'⟩)
  have v := (card_le_card sh).trans (card_union_le _ _)
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at v
  apply le_trans _ v
  apply card_le_card_of_injOn (fun n => n+(r-k)*a)
  · intro n hn
    obtain ⟨lt,s,hs,hc,he⟩ := h n hn
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_of_lt_of_le lt
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _))),s+Multiset.replicate (r-k) a,?_,?_,?_⟩
    · intro b hb
      rcases Multiset.mem_add.mp hb with h'|h'
      · exact hs _ h'
      · rwa [(Multiset.mem_replicate.mp h').2]
    · rw [Multiset.card_add,Multiset.card_replicate,hc]; omega
    · rw [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,he]
  · exact fun _ _ _ _ => Nat.add_right_cancel

def repeated (A : Set ℕ) (k N : ℕ) := (range N).filter fun t =>
    ∃ s : Finset ℕ, s.card=k ∧ s.val.sum=t ∧ t+t<N ∧ best A (s.val+s.val)

lemma heavyLayer (A : Set ℕ) {r : ℕ} (c : Composition r) (hc : c ∈ heavy r) (N : ℕ) :
    #(layer A N c) ≤ #(repeated A c.length N) := by
  have sel : ∀ n : ℕ, ∃ s, n ∈ layer A N c →
      rep A r n s ∧ best A s ∧ (pattern s).blocks = c.blocks := by
    intro n
    by_cases hn : n ∈ layer A N c
    · obtain ⟨s,h⟩ := (mem_filter.mp hn).2
      exact ⟨s,fun _ => h⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose f hf using sel
  apply card_le_card_of_injOn (fun n => (f n).toFinset.val.sum)
  · intro n hn
    obtain ⟨⟨_,_,he⟩,hb,hp⟩ := hf n hn
    have le : (f n).toFinset.val + (f n).toFinset.val ≤ f n := by
      apply Multiset.le_iff_count.mpr
      intro i
      rw [Multiset.count_add]
      change (f n).dedup.count i + (f n).dedup.count i ≤ _
      rw [Multiset.count_dedup]
      by_cases h : i ∈ f n
      · have p := Multiset.count_pos.mpr h
        have q : (f n).count i ≠ 1 := by
          intro e
          apply (mem_filter.mp hc).2
          rw [← hp]
          exact List.mem_map.mpr ⟨i,by simpa using h,e⟩
        simp only [h,ite_true] 
        omega
      · simp [h]
    have e := congrArg Multiset.sum (Multiset.sub_add_cancel le)
    rw [Multiset.sum_add,Multiset.sum_add,he] at e
    have hn' := mem_range.mp (mem_filter.mp hn).1
    refine mem_filter.mpr ⟨mem_range.mpr (show (f n).toFinset.val.sum < N by omega),(f n).toFinset,
      ?_,rfl,by change (f n).toFinset.val.sum + (f n).toFinset.val.sum < N; omega,hereditary hb le⟩
    simpa [pattern,Composition.length] using congrArg List.length hp
  · intro n hn m hm he
    obtain ⟨hn',hs,hp⟩ := hf n hn
    obtain ⟨hm',ht,hq⟩ := hf m hm
    exact hn'.2.2.symm.trans ((decode hs ht (hp.trans hq.symm) he).trans hm'.2.2)

lemma uniform_sparse (r k m : ℕ) (hk : k+k ≤ r) :
    ∃ C : ℕ, ∀ (A : Set ℕ) (a N : ℕ), a ∈ A → m * #(repeated A k N) ≤ #(ordinary A r N) + (C + r*a) := by
  obtain ⟨B,hB⟩ := peak_bound k m
  refine ⟨m*B,fun A a N ha => ?_⟩
  let T := repeated A k N
  have sel : ∀ i : ℕ, ∃ s : Finset ℕ, i ∈ T → s.card = k ∧ s.val.sum=i ∧ i+i<N ∧ best A (s.val+s.val) := by
    intro i
    by_cases h : i ∈ T
    · obtain ⟨s,h'⟩ := (mem_filter.mp h).2
      exact ⟨s,fun _ => h'⟩
    · exact ⟨∅,fun e => (h e).elim⟩
  choose S hs using sel
  have ha' (i) (hi : i ∈ T) (x) (hx : x ∈ (S i).val) : x ∈ A :=
    (hs i hi).2.2.2.1 _ (Multiset.mem_add.mpr (Or.inl hx))
  have pk : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u+w=v+v → W (S u).val + W (S w).val ≤ 2*W (S v).val := by
    intro u hu v hv w hw e
    have aux := (hs v hv).2.2.2.2 ((S u).val + (S w).val) (by
      refine ⟨fun x hx => (Multiset.mem_add.mp hx).elim (ha' u hu x) (ha' w hw x),?_,?_⟩
      · simp only [Multiset.card_add,card_val,(hs u hu).1,(hs v hv).1,(hs w hw).1]
      · simp only [Multiset.sum_add,(hs u hu).2.1,(hs v hv).2.1,(hs w hw).2.1,e])
    simpa only [W,Multiset.map_add,Multiset.sum_add,two_mul] using aux
  by_cases hd : #(T+T) ≤ m*#T
  · have le := hB T S 0 hd (fun i hi => ⟨(hs i hi).1,by simpa using (hs i hi).2.1⟩) pk
    exact (Nat.mul_le_mul_left m le).trans (by omega)
  have bound : #(T+T) ≤ #(ordinary A r N) + r*a := by
    apply prefixCount A a ha hk
    intro n hn
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hn
    obtain ⟨c,d,e,_⟩ := hs u hu
    obtain ⟨i,j,l,_⟩ := hs v hv
    refine ⟨by omega,(S u).val+(S v).val,fun x hx => (Multiset.mem_add.mp hx).elim (ha' u hu x) (ha' v hv x),?_,?_⟩
    · simp [c,i]
    · rw [Multiset.sum_add,d,j]
  change m * #T ≤ _
  omega

lemma heavy_length {r : ℕ} (c : Composition r) (hc : c ∈ heavy r) : c.length+c.length ≤ r := by
  have gen (s : List ℕ) (h : ∀ i ∈ s, 2 ≤ i) : s.length+s.length ≤ s.sum := by
    induction s with
    | nil => simp
    | cons a s ih =>
      have h1 := h a (by simp)
      have h2 := ih (fun i hi => h i (by simp [hi]))
      rw [List.length_cons,List.sum_cons]; omega
  exact (gen _ (in_lists.mp (mem_image_of_mem Composition.blocks hc)).2).trans_eq c.blocks_sum
end
end Support339

end

/-! ## Ratio -/
section
open Finset Filter Topology
open scoped Classical
namespace Support339
lemma padWide (A : Set ℕ) {r m H k N : ℕ} (U : Finset ℕ) (hu : U.card = m+r)
    (ha : ∀ x ∈ U, x ∈ A) (small : ∀ x ∈ U, x ≤ H) (hk : k ≤ r) :
    m * (distinct A k N).card ≤
    (m+r) * (distinct A (k+1) (N+H)).card := by
  let B := distinct A k N
  let G := distinct A (k+1) (N+H)
  have sel : ∀ b : ℕ, ∃ s : Finset ℕ, s.card ≤ k ∧
      (b ∈ B → (∀ a ∈ s, a ∈ A) ∧ s.card = k ∧ s.val.sum = b) := by
    intro b
    by_cases hb : b ∈ B
    · obtain ⟨s,hs,hc,he⟩ := (mem_filter.mp hb).2
      exact ⟨s,hc.le,fun _ => ⟨hs,hc,he⟩⟩
    · exact ⟨∅,by simp,fun h => (hb h).elim⟩
  choose F hF ext using sel
  let P := B.sigma (fun b => U \ F b : ℕ → Finset ℕ)
  have lower : m*B.card ≤ P.card := by
    rw [mul_comm]
    unfold P
    rw [card_sigma]
    calc
      _ = ∑ _b ∈ B, m := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro b _
        have i := card_sdiff_add_card_inter U (F b)
        have j := (card_le_card (inter_subset_right (s₁ := U) (s₂ := F b))).trans (hF b)
        omega
  have upper : P.card ≤ (U ×ˢ G).card := by
    apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℕ => (p.2,p.1+p.2))
    · rintro ⟨b,u⟩ hp
      obtain ⟨hb,hu'⟩ := mem_sigma.mp hp
      obtain ⟨hx,hf⟩ := mem_sdiff.mp hu'
      have hl := mem_range.mp (mem_filter.mp hb).1
      obtain ⟨hs,hc,he⟩ := ext b hb
      refine mem_product.mpr ⟨hx,mem_filter.mpr
        ⟨mem_range.mpr (Nat.add_lt_add_of_lt_of_le hl (small u hx)),insert u (F b),?_,?_,?_⟩⟩
      · simpa only [forall_mem_insert] using And.intro (ha u hx) hs
      · rw [card_insert_of_notMem hf,hc]
      · rw [Finset.sum_val, sum_insert hf, ← Finset.sum_val, he]; exact Nat.add_comm _ _
    · rintro ⟨b,u⟩ _ ⟨d,v⟩ _ e
      change (u,b+u) = (v,d+v) at e
      obtain ⟨rfl,h⟩ := Prod.mk.inj e
      rw [Nat.add_right_cancel h]
  rw [card_product,hu] at upper
  exact lower.trans upper

lemma padExact (A : Set ℕ) {r m H k N : ℕ} (U : Finset ℕ) (hu : U.card = m+r)
    (ha : ∀ x ∈ U, x ∈ A) (small : ∀ x ∈ U, x ≤ H) (hk : k ≤ r) :
    m * (distinct A k N).card ≤
    (m+r) * ((distinct A (k+1) N).card + H) := by
  have wide := padWide A (k:=k) (N:=N) U hu ha small hk
  let G := distinct A (k+1) (N+H)
  have shift : G ⊆ distinct A (k+1) N ∪ Ico N (N+H) := by
    intro n hn
    obtain ⟨hn',h⟩ := mem_filter.mp hn
    by_cases ht : n < N
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr ht,h⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,mem_range.mp hn'⟩)
  have sh := (card_le_card shift).trans (card_union_le _ _)
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at sh
  exact wide.trans (Nat.mul_le_mul_left _ sh)

def D (r : ℕ) := 2^(r-1)-Nat.fib (r-1)
def E (r : ℕ) := D r * r*r + Nat.fib (r-1)
/-- Common count for both proofs. L bounds m times each restricted layer. -/
lemma splitCounts (r m : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℕ, ∀ (A : Set ℕ) (a N L : ℕ), a ∈ A →
    (∀ k ≤ r, m * #(distinct A k N) ≤ L) →
    m * #(ordinary A r N) ≤ D r * L + Nat.fib (r-1)*(#(ordinary A r N)+(C+r*a)) := by
  have each (c : Composition r) : ∃ C : ℕ, ∀ (A : Set ℕ) (a N : ℕ), a ∈ A → c ∈ heavy r →
      m*#(layer A N c) ≤ #(ordinary A r N)+(C+r*a) := by
    by_cases hc : c ∈ heavy r
    · obtain ⟨C,hC⟩ := uniform_sparse r c.length m (heavy_length c hc)
      exact ⟨C,fun A a N ha _ => (Nat.mul_le_mul_left _ (heavyLayer A c hc N)).trans (hC A a N ha)⟩
    · exact ⟨0,fun _ _ _ _ h => (hc h).elim⟩
  choose Z hZ using each
  let B := (heavy r).sup Z
  let C := (univ : Finset (Composition r)) \ heavy r
  have fib : #(heavy r) = Nat.fib (r-1) := by
    have e := heavy_card (r-1)
    rw [show r-1+1=r by omega] at e
    exact e
  have sz : #C = D r := by simp [C,D,card_sdiff_of_subset (subset_univ _),composition_card,fib]
  refine ⟨B,fun A a N L ha' lim => ?_⟩
  have inc : ordinary A r N ⊆ C.biUnion (layer A N) ∪ (heavy r).biUnion (layer A N) := by
    intro n hn
    obtain ⟨hn',h⟩ := mem_filter.mp hn
    obtain ⟨s,hs,hb⟩ := exists_best h
    have cc : ∃ c : Composition r, (pattern s).blocks = c.blocks := by
      rw [← hs.2.1]
      exact ⟨pattern s,rfl⟩
    obtain ⟨c,hc⟩ := cc
    have t : n ∈ layer A N c := mem_filter.mpr ⟨hn',s,hs,hb,hc⟩
    by_cases e : c ∈ heavy r
    · exact mem_union_right _ (mem_biUnion.mpr ⟨c,e,t⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨mem_univ _,e⟩,t⟩)
  have good : m*#(C.biUnion (layer A N)) ≤ D r * L := by
    rw [← sz]
    apply (Nat.mul_le_mul_left m card_biUnion_le).trans
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro c _
    exact (Nat.mul_le_mul_left m (layer_bound A N c)).trans
      (lim c.length c.length_le)
  have bad : m*#((heavy r).biUnion (layer A N)) ≤ Nat.fib (r-1)*(#(ordinary A r N)+(B+r*a)) := by
    rw [← fib]
    apply (Nat.mul_le_mul_left m card_biUnion_le).trans
    rw [mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun c hc => (hZ c A a N ha' hc).trans (Nat.add_le_add_left (Nat.add_le_add_right (le_sup (f:=Z) hc) _) _))
  apply (Nat.mul_le_mul_left m ((card_le_card inc).trans (card_union_le _ _))).trans
  rw [mul_add]
  exact Nat.add_le_add good bad

lemma countsCore (r m : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℕ, ∀ (A : Set ℕ) (a H N : ℕ), a ∈ A →
    (∀ k < r, m * #(distinct A k N) ≤ (m+r) * (#(distinct A (k+1) N) + H)) →
    m * #(ordinary A r N) ≤ m * D r * #(distinct A r N) + E r * #(ordinary A r N) +
      (D r * r * (r*(r*a)+(m+r)*H) + Nat.fib (r-1)*(C+r*a)) := by
  obtain ⟨B,hB⟩ := splitCounts r m hr
  refine ⟨B,fun A a H N ha' padBound => ?_⟩
  let F := r*(#(ordinary A r N)+r*a)+(m+r)*H
  have it (k j : ℕ) (e : k+j=r) :
      m*#(distinct A k N) ≤ m*#(distinct A r N) + j*F := by
    induction j generalizing k with
    | zero => simp [show k=r by omega]
    | succ j ih =>
      have step := padBound k (by omega)
      have low : #(distinct A (k+1) N) ≤ #(ordinary A r N)+r*a := by
        apply prefixCount A a ha' (by omega : k+1 ≤ r)
        intro x hx
        obtain ⟨lt,s,h,c,d⟩ := mem_filter.mp hx
        exact ⟨mem_range.mp lt,s.val,h,c,d⟩
      have next := ih (k+1) (by omega)
      unfold F at *
      nlinarith only [step,Nat.mul_le_mul_left r low,next]
  have lim (k : ℕ) (hk : k ≤ r) :
      m*#(distinct A k N) ≤ m*#(distinct A r N)+r*F :=
    (it k (r-k) (by omega)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le r _)) _)
  apply (hB A a N _ ha' lim).trans
  unfold F E
  exact le_of_eq (by ring)

lemma counts (A : Set ℕ) (hi : A.Infinite) (r m : ℕ) (hr : 2 ≤ r) (_hm : 0 < m) :
    ∃ C : ℕ, ∀ N, m * #(ordinary A r N) ≤
      m * D r * #(distinct A r N) + E r * #(ordinary A r N) + C := by
  obtain ⟨U,ha,hu⟩ := hi.exists_subset_card_eq (m+r)
  let H := U.sup id
  obtain ⟨a,ha'⟩ := hi.nonempty
  obtain ⟨C,hC⟩ := countsCore r m hr
  refine ⟨_,fun N => hC A a H N ha' (fun k hk =>
    padExact A U hu (fun _ hx => ha hx) (fun _ hx => le_sup (f:=id) hx) hk.le)⟩

lemma grows (A : Set ℕ) (hi : A.Infinite) (r C : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ N in atTop, C ≤ #(ordinary A r N) := by
  obtain ⟨T,ha,ht⟩ := hi.exists_subset_card_eq C
  obtain ⟨a,h⟩ := hi.nonempty
  filter_upwards [eventually_gt_atTop (T.sup id + (r-1)*a)] with N hn
  rw [← ht]
  apply card_le_card_of_injOn (fun x => x+(r-1)*a)
  · intro x hx
    have le : x ≤ T.sup id := le_sup (f:=id) hx
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_le_of_lt (Nat.add_le_add_right le _) hn),
      x ::ₘ Multiset.replicate (r-1) a,?_,?_,?_⟩
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl|hy
      · exact ha hx
      · rwa [(Multiset.mem_replicate.mp hy).2]
    · rw [Multiset.card_cons,Multiset.card_replicate]; omega
    · rw [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul]
  · exact fun _ _ _ _ => Nat.add_right_cancel

theorem fibonacci_comparison (A : Set ℕ) (hi : A.Infinite) {r : ℕ} (hr : 2 ≤ r)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N in atTop,
    (#(ordinary A r N):ℝ) ≤ ((D r:ℝ)+ε) * #(distinct A r N) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (((E r:ℝ)+1) * (D r + ε) / ε + (E r:ℝ)+1)
  have hp : (E r:ℝ)+1 < m := by
    have : 0 ≤ ((E r:ℝ)+1) * (D r + ε) / ε := by positivity
    linarith
  have hpos : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  obtain ⟨C,hC⟩ := counts A hi r m hr hpos
  filter_upwards [grows A hi r C (by omega)] with N hn
  have h : (m:ℝ)*#(ordinary A r N) ≤ m*(D r:ℝ)*#(distinct A r N)+E r*(#(ordinary A r N):ℝ)+C := by
    exact_mod_cast hC N
  have t : (C:ℝ) ≤ #(ordinary A r N) := by exact_mod_cast hn
  have b : ((E r:ℝ)+1) * (D r + ε) < (m:ℝ)*ε :=
    (div_lt_iff₀ hε).mp (by linarith)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith only [t,h,mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg (α:=ℝ) #(distinct A r N))]

theorem fibonacci_ratio (A : Set ℕ) (hi : A.Infinite) {r : ℕ} (hr : 2 ≤ r) :
    (∀ᶠ N in atTop, 0 < #(distinct A r N)) ∧
    limsup (fun N => (#(ordinary A r N) : ℝ) / #(distinct A r N)) atTop ≤
      ((2^(r-1)-Nat.fib (r-1) : ℕ):ℝ) := by
  have pos : ∀ᶠ N in atTop, 0 < #(distinct A r N) := by
    filter_upwards [grows A hi r 1 (by omega),fibonacci_comparison A hi hr 1 (by norm_num)] with N hu h
    by_contra! hh
    rw [show #(distinct A r N) = 0 by omega,Nat.cast_zero,mul_zero] at h
    exact (not_lt_of_ge h) (by exact_mod_cast hu)
  refine ⟨pos,?_⟩
  change _ ≤ (D r:ℝ)
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x:=(0:ℝ)) (fun _ => by positivity)) ?_
  filter_upwards [pos,fibonacci_comparison A hi hr _ (sub_pos.mpr hb)] with N hn h
  rw [div_le_iff₀ (by positivity : 0 < (#(distinct A r N):ℝ))]
  rwa [add_sub_cancel] at h

theorem fib_densities (A : Set ℕ) (hi : A.Infinite) {r : ℕ} (hr : 2 ≤ r) :
    liminf (freq (ordinary A r)) atTop ≤ D r * liminf (freq (distinct A r)) atTop ∧
    limsup (freq (ordinary A r)) atTop ≤ D r * limsup (freq (distinct A r)) atTop := by
  refine transfer _ _ _ (by positivity) (freq_bounds (fun _ => filter_subset _ _))
    (freq_bounds (fun _ => filter_subset _ _)) ?_
  intro ε he
  filter_upwards [fibonacci_comparison A hi hr ε he] with N hn
  have h := div_le_div_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) N)
  rw [mul_div_assoc,add_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right he.le (freq_bounds (S:=distinct A r) (fun _ => filter_subset _ _) N).2))

lemma lower_basis_fib {r : ℕ} {A : Set ℕ} (h : basis A r) (hr : 2 ≤ r) :
    1 ≤ (D r : ℝ) * density A r := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  have hi : A.Infinite := by
    intro fin
    obtain ⟨m,hm⟩ := fin.bddAbove
    obtain ⟨s,hs,hc,he⟩ := hK (K + r*m+1) (by omega)
    have e := Multiset.sum_le_card_nsmul s m (fun x hx => hm (hs x hx))
    rw [smul_eq_mul,hc,he] at e
    omega
  refine le_trans ?_ (fib_densities A hi hr).1
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun n =>
    (freq_bounds (S:=ordinary A r) (fun _ => filter_subset _ _) n).2))
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ)).eventually (gt_mem_nhds (sub_pos.mpr hb))] with N hn ht
  have sub : Ico K N ⊆ ordinary A r N := fun x hx =>
    mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hx).2,hK x (mem_Ico.mp hx).1⟩
  have sz := card_le_card sub
  rw [Nat.card_Ico] at sz
  have le : (N:ℝ) ≤ #(ordinary A r N) + (K:ℝ) := by exact_mod_cast (show N ≤ #(ordinary A r N) + K by omega)
  unfold freq
  rw [le_div_iff₀ (by positivity : (0:ℝ) < N)]
  have e := (div_lt_iff₀ (by positivity : (0:ℝ) < N)).mp ht
  linarith


lemma lower_c_fib {r : ℕ} (hr : 2 ≤ r) : 1 / (D r:ℝ) ≤ c r := by
  have cov : covers 1 ∅ 0 := fun n => ⟨0,by simp,by simp,Subsingleton.elim _ _⟩
  obtain ⟨A,ha,_⟩ := exact_candidate (by decide) cov (by omega : 0 < r)
  unfold c
  refine le_csInf ⟨density A r,A,ha,rfl⟩ ?_
  rintro _ ⟨S,hS,rfl⟩
  have h := lower_basis_fib hS.1 hr
  have dp : 0 < (D r:ℝ) := by
    by_contra! hh
    have z := le_antisymm hh (Nat.cast_nonneg _)
    rw [z,zero_mul] at h
    norm_num at h
  rw [div_le_iff₀ dp,mul_comm]
  exact h
theorem order_two (A : Set ℕ) (hi : A.Infinite) :
    liminf (freq (ordinary A 2)) atTop = liminf (freq (distinct A 2)) atTop ∧
    limsup (freq (ordinary A 2)) atTop = limsup (freq (distinct A 2)) atTop := by
  have h := fib_densities A hi (r:=2) le_rfl
  norm_num [D,Nat.fib] at h
  have sub (N : ℕ) : distinct A 2 N ⊆ ordinary A 2 N := by
    intro n hn
    obtain ⟨hn',s,ha,hc,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn',s.val,ha,hc,he⟩
  have h' := transfer (freq (distinct A 2)) (freq (ordinary A 2)) 1 zero_le_one
    (freq_bounds (fun _ => filter_subset _ _)) (freq_bounds (fun _ => filter_subset _ _))
    (by
      intro ε he
      filter_upwards with N
      rw [one_mul]
      apply le_add_of_le_of_nonneg _ he.le
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (sub N))) (by positivity))
  simp only [one_mul] at h'
  exact ⟨le_antisymm h.1 h'.1,le_antisymm h.2 h'.2⟩

lemma lower_c {r : ℕ} (hr : 2 ≤ r) : (1/2:ℝ)^r ≤ c r := by
  have cov : covers 1 ∅ 0 := fun n => ⟨0,by simp,by simp,Subsingleton.elim _ _⟩
  obtain ⟨A,ha,_⟩ := exact_candidate (by decide) cov (by omega : 0 < r)
  unfold c
  refine le_csInf ⟨density A r,A,ha,rfl⟩ ?_
  rintro _ ⟨S,hS,rfl⟩
  have hb : (D r : ℝ) ≤ 2^r := by
    exact_mod_cast ((Nat.sub_le (2^(r-1)) (Nat.fib (r-1))).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1)))
  rw [div_pow,one_pow,div_le_iff₀ (by positivity : (0:ℝ)<2^r),mul_comm]
  exact (lower_basis_fib hS.1 hr).trans (mul_le_mul_of_nonneg_right hb (density_nonneg _ _))
#print axioms fibonacci_ratio
#print axioms lower_c_fib
end Support339

end

/-! ## Rate -/
section
open Finset Filter Topology
open scoped Classical
namespace Support339

lemma middle_sq (k : ℕ) (hk : 1 ≤ k) : (4^k)^2 ≤ 4*k*k.centralBinom^2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    apply le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    rw [show (k+1)*(4*(k+1)*(k+1).centralBinom^2) =
      4*((k+1)*(k+1).centralBinom)^2 by ring,Nat.succ_mul_centralBinom_succ,pow_succ (4:ℕ)]
    nlinarith only [Nat.mul_le_mul_left (16*(k+1)) ih, Nat.zero_le (k.centralBinom^2)]

theorem upper_exponential (r : ℕ) (hr : 10 ≤ r) :
    ((2:ℝ)^r * c r)^2 ≤ 1048576 * (r:ℝ)^5 := by
  let l := Nat.log 2 r + 2
  let k := r - l - 1
  have big (n : ℕ) (hn : 5 ≤ n) : n+5 < 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  have ll : Nat.log 2 r < r-5 := Nat.log_lt_of_lt_pow (by omega) (by
    have := big (r-5) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this)
  have kl : k+l+1 = r := by unfold k l; omega
  have hk : 1 ≤ k := by unfold k l; omega
  have cl : 2*k ≤ k.centralBinom := by simpa using Nat.choose_le_centralBinom 1 k
  have even := Nat.mul_div_cancel' (Nat.two_dvd_centralBinom_of_one_le hk)
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (k.centralBinom/2) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have upper : p ≤ k.centralBinom := by omega
  have hl : p < 2^(2^l) := by
    apply lt_of_le_of_lt (upper.trans (Nat.centralBinom_le_four_pow k))
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    unfold l
    rw [pow_succ]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
    omega
  obtain ⟨G,hg,hc⟩ := cyclic_cover (show k < p by omega) upper l hl
  have cov : covers p G (k+l) := fun n => hc n
  obtain ⟨A,ha,hu⟩ := exact_candidate hp.pos cov (by omega : k+l < r)
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have cr : c r * (p:ℝ) ≤ 2^r*4 := by
    refine le_trans ((le_div_iff₀ pp).mp ((upper_c ha).trans hu)) ?_
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have cp : (k.centralBinom:ℝ) ≤ 2*p := by exact_mod_cast (show k.centralBinom ≤ 2*p by omega)
  have st : (4:ℝ)^r ≤ (4:ℝ)^k * (8*r)^2 := by
    have h : (2:ℝ)^(l+1) ≤ 8*r := by
      have t : (2:ℝ)^(Nat.log 2 r) ≤ r := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : r ≠ 0)
      unfold l
      rw [pow_succ,pow_add]
      linarith
    calc
      _ = (4:ℝ)^k * (2^(l+1))^2 := by
        rw [← pow_mul,mul_comm (l+1),pow_mul,show (2:ℝ)^2 = 4 by norm_num,← pow_add,← Nat.add_assoc,kl]
      _ ≤ _ := by gcongr
  have cn : 0 ≤ c r := le_trans (by positivity) (lower_c (by omega : 2 ≤ r))
  have bound : 2^r*c r * k.centralBinom ≤ (4:ℝ)^k * (512 * (r:ℝ)^2) := by
    calc
      _ ≤ 2^r*c r * (2*p) := by gcongr
      _ = 2*2^r*(c r * p) := by ring
      _ ≤ 2*2^r*(2^r*4) := by gcongr
      _ = 8*(4:ℝ)^r := by rw [show (4:ℝ)^r = 2^r*2^r by rw [← mul_pow]; norm_num]; ring
      _ ≤ _ := by linarith only [st]
  have middle : ((4:ℝ)^k)^2 ≤ 4*r*(k.centralBinom:ℝ)^2 := by
    exact_mod_cast ((middle_sq k hk).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (show k ≤ r by omega))))
  have mp : 0 < (k.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos k
  apply le_of_mul_le_mul_right _ (show 0 < (k.centralBinom:ℝ)^2 by positivity)
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) bound 2).trans
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right middle (show (0:ℝ) ≤ (512 * (r:ℝ)^2)^2 by positivity)]

theorem optimal_exponential_rate :
    Tendsto (fun r : ℕ => (c r)^((r:ℝ)⁻¹)) atTop (𝓝 (1/2:ℝ)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with r hr
    have h := Real.rpow_le_rpow (by positivity) (lower_c hr) (by positivity : 0 ≤ (r:ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by norm_num) (by omega)] at h
    exact hb.trans_le h
  · have b1 : 1 < 2*b := by linarith
    have b2 : 1 < (2*b)^2 := by nlinarith
    have bp : 0 < b := by linarith
    have tend := tendsto_pow_const_div_const_pow_of_one_lt 5 b2
    filter_upwards [eventually_ge_atTop 10,tend.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1048576))] with r hr hy
    have y := (div_lt_iff₀ (by positivity : 0 < ((2*b)^2)^r)).mp hy
    have h : (2:ℝ)^r*c r < 2^r*b^r := by
      apply (pow_lt_pow_iff_left₀ (by have h := lower_c (show 2 ≤ r by omega); exact mul_nonneg (by positivity) (le_trans (by positivity) h)) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
      rw [← mul_pow,← pow_mul,mul_comm r,pow_mul]
      linarith only [upper_exponential r hr,y]
    have hc := lt_of_mul_lt_mul_left h (by positivity)
    have cn : 0 ≤ c r := le_trans (by positivity) (lower_c (by omega : 2 ≤ r))
    have he := Real.rpow_lt_rpow cn hc (by positivity : (0:ℝ) < (r:ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast bp.le (by omega)] at he
#print axioms optimal_exponential_rate
end Support339
end

/-! ## Padding -/
section
open Finset Filter Topology
open scoped Classical
namespace Support339

/-- A zero-cost cutoff, larger than any sum of at most r terms. -/
def fullCut (S : Finset ℕ) (r : ℕ) := r * S.sup id + 1

lemma fits (S : Finset ℕ) {r : ℕ} (s : Multiset ℕ) (h : ∀ x ∈ s, x ∈ S)
    (k : s.card ≤ r) : s.sum < fullCut S r := by
  have e := Multiset.sum_le_card_nsmul s (S.sup id) (fun x hx => le_sup (f:=id) (h x hx))
  rw [smul_eq_mul] at e
  exact Nat.lt_succ_of_le (e.trans (Nat.mul_le_mul_right _ k))

lemma memDistinct {A : Set ℕ} {n r N : ℕ} :
    n ∈ distinct A r N ↔ n ∈ range N ∧ ∃ s : Finset ℕ,
      (∀ x ∈ s, x ∈ A) ∧ s.card = r ∧ s.val.sum = n := mem_filter

/-- Count all legal pairs using the whole set S. For each sum of k distinct
terms at least |S|-k choices remain. No cutoff term occurs. -/
theorem full_padding (S : Finset ℕ) {k r : ℕ} (hk : k < r) (hn : r ≤ #S) :
    (#S-k)*#(distinct S k (fullCut S r)) ≤ #S*#(distinct S (k+1) (fullCut S r)) := by
  have wide := padWide (↑S) (N:=fullCut S r) (k:=k) (r:=k) (m:=#S-k) (H:=S.sup id)
    S (by omega) (fun _ hx => hx) (fun _ hx => le_sup (f:=id) hx) le_rfl
  rw [Nat.sub_add_cancel (by omega : k ≤ #S)] at wide
  apply wide.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn'
  obtain ⟨_,s,ha,hc,rfl⟩ := memDistinct.mp hn'
  exact memDistinct.mpr ⟨mem_range.mpr (fits S s.val ha (by rw [card_val,hc]; omega)),s,ha,hc,rfl⟩

noncomputable def rho (n r : ℕ) : ℝ :=
  ∏ i ∈ range r, (n:ℝ) / (n-i)

lemma factor_limit (i : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ) / (n-i)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (i:ℝ))
  have t := h.inv₀ (by norm_num)
  rw [sub_zero,inv_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h0 : (n:ℝ) ≠ 0 := by positivity
  rw [← div_self h0,div_sub_div_same,inv_div]

theorem rho_limit (r : ℕ) : Tendsto (fun n => rho n r) atTop (𝓝 1) := by
  simpa [rho] using (tendsto_finsetProd (f:=fun i n : ℕ => (n:ℝ) / (n-i))
    (a:=fun _ => (1:ℝ)) (range r) (fun i _ => factor_limit i))

/-- The leading padding loss is exactly r(r-1)/(2n). -/
theorem rho_first_order (r : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(rho n r-1)) atTop (𝓝 ((r:ℝ)*(r-1)/2)) := by
  induction r with
  | zero => simp [rho]
  | succ r ih =>
    have t := (ih.mul (factor_limit r)).add ((factor_limit r).const_mul (r:ℝ))
    rw [show (r:ℝ)*(r-1)/2*1+r*1 = (↑(r+1:ℕ):ℝ)*(↑(r+1:ℕ)-1)/2 by push_cast; ring] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop r] with n hn
    have hn' : (0:ℝ) < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
    simp only [rho,prod_range_succ]
    field_simp
    ring

theorem padding_product (S : Finset ℕ) {r k : ℕ} (hk : k ≤ r) (hn : r ≤ #S) :
    (#(distinct S k (fullCut S r)):ℝ) ≤ rho #S r * #(distinct S r (fullCut S r)) := by
  let R := fun i => (#(distinct S i (fullCut S r)):ℝ)
  have hR (i) : 0 ≤ R i := Nat.cast_nonneg _
  have chain (j : ℕ) (hj : j ≤ r) (hle : k ≤ j) : R k ≤ rho #S j * R j := by
    induction j, hle using Nat.le_induction with
    | base =>
      have lo : (1:ℝ) ≤ rho #S k := by
        apply Finset.one_le_prod₀
        intro i hi
        have h : (i:ℝ) < #S := by exact_mod_cast (mem_range.mp hi).trans_le (hk.trans hn)
        exact (one_le_div (sub_pos.mpr h)).mpr (sub_le_self _ (by positivity))
      exact le_mul_of_one_le_left (hR k) lo
    | succ j _ ih =>
      have h : (j:ℝ) < #S := by exact_mod_cast (show j < #S by omega)
      have step : ((#S:ℝ)-j)*R j ≤ (#S:ℝ)*R (j+1) := by
        rw [← Nat.cast_sub (by omega : j ≤ #S)]
        unfold R
        exact_mod_cast full_padding S hj hn
      have s : R j ≤ ((#S:ℝ)/(#S-j))*R (j+1) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h),mul_comm]
        exact step
      apply (ih (by omega)).trans
      rw [rho, rho,prod_range_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left s
      apply prod_nonneg
      intro i hi
      have lt : (i:ℝ) < #S := by exact_mod_cast (mem_range.mp hi).trans_le (show j ≤ #S by omega)
      exact div_nonneg (by positivity) (sub_pos.mpr lt).le
  exact chain r le_rfl hk
end Support339
end

/-! ## FiniteSets -/
section
open Finset Filter Topology
open scoped Classical
namespace Support339

/-- The exact finite estimate before taking the large-set limit. -/
theorem product_estimate (r m : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℕ, ∀ S : Finset ℕ, 0 ∈ S → r ≤ #S →
      let N := fullCut S r
      (m:ℝ) * #(ordinary S r N) ≤
        D r * ((m:ℝ) * rho #S r * #(distinct S r N)) +
          Nat.fib (r-1) * ((#(ordinary S r N):ℝ) + C) := by
  obtain ⟨C,hC⟩ := splitCounts r m hr
  refine ⟨C,fun S hz hs => ?_⟩
  let N := fullCut S r
  let P := (m:ℝ) * rho #S r * #(distinct S r N)
  have bound (k : ℕ) (hk : k ≤ r) : m * #(distinct S k N) ≤ ⌊P⌋₊ := by
    apply Nat.le_floor
    push_cast
    unfold P
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (padding_product S hk hs) (Nat.cast_nonneg m)
  have hp : 0 ≤ P := by
    unfold P
    apply mul_nonneg _ (by positivity)
    apply mul_nonneg (by positivity)
    apply prod_nonneg
    intro j hj
    have h : (j:ℝ) < #S := by exact_mod_cast (mem_range.mp hj).trans_le hs
    exact div_nonneg (by positivity) (sub_pos.mpr h).le
  have raw := hC S 0 N _ hz bound
  simp only [Nat.mul_zero,Nat.add_zero] at raw
  have b := Nat.cast_le (α:=ℝ) |>.mpr raw
  push_cast at b
  exact b.trans (add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le hp) (Nat.cast_nonneg _)) le_rfl)

theorem finite_nat (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, ∀ S : Finset ℕ, 0 ∈ S → L ≤ S.card →
    (#(ordinary S r (fullCut S r)):ℝ) ≤ ((D r:ℝ)+ε) * #(distinct S r (fullCut S r)) := by
  let F : ℝ := Nat.fib (r-1)
  obtain ⟨m,hm⟩ := exists_nat_gt ((F+1)*((D r:ℝ)+ε)/ε + (F+1))
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hp : F+1 < m := by
    have : 0 ≤ (F+1)*((D r:ℝ)+ε)/ε := by positivity
    linarith
  have gap : ((D r:ℝ)*m)*1 < ((m:ℝ)-(F+1))*(D r+ε) := by
    have g : (F+1)*((D r:ℝ)+ε) < (m:ℝ)*ε := (div_lt_iff₀ he).mp (by linarith)
    linarith
  obtain ⟨C,hC⟩ := product_estimate r m hr
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (((rho_limit r).const_mul ((D r:ℝ)*m)).eventually (gt_mem_nhds gap))
  refine ⟨L+r+Nat.fib (r-1)*C,fun S hz hs => ?_⟩
  let N := fullCut S r
  have grow : #S ≤ #(ordinary S r N) := by
    apply card_le_card
    intro x hx
    let s := x ::ₘ Multiset.replicate (r-1) 0
    have ha : ∀ y ∈ s, y ∈ S := by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl|hy
      · exact hx
      · rwa [(Multiset.mem_replicate.mp hy).2]
    have hc : s.card = r := by simp only [s,Multiset.card_cons,Multiset.card_replicate]; omega
    have eq : s.sum = x := by simp [s]
    exact mem_filter.mpr ⟨mem_range.mpr (eq ▸ fits S s ha hc.le : x < N),s,ha,hc,eq⟩
  have b : ((D r:ℝ)*m)*rho #S r ≤ ((m:ℝ)-(F+1))*(D r+ε) :=
    (hL #S (by omega)).le
  have t : F*C ≤ (#(ordinary S r N):ℝ) := by
    unfold F
    exact_mod_cast (show Nat.fib (r-1)*C ≤ #(ordinary S r N) by omega)
  have raw : (m:ℝ)*#(ordinary S r N) ≤ D r * ((m:ℝ)*rho #S r*#(distinct S r N)) +
      F*((#(ordinary S r N):ℝ)+C) := hC S hz (by omega)
  change (#(ordinary S r N):ℝ) ≤ ((D r:ℝ)+ε) * #(distinct S r N)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith only [t,raw,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) #(distinct S r N))]

/-- All integer sums of exactly r terms, requiring no repeats when b is true. -/
def integerSums (A : Finset ℤ) (r : ℕ) (b : Bool) : Set ℤ :=
  {n | ∃ s : Multiset ℤ, (∀ x ∈ s, x ∈ A) ∧ s.card = r ∧ s.sum = n ∧ (b = true → s.Nodup)}

lemma shift_sum (a : ℤ) (s : Multiset ℕ) :
    (s.map (fun x : ℕ => (x:ℤ)+a)).sum = (s.sum:ℤ) + s.card*a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,Multiset.card_cons]
    push_cast
    ring

lemma shifted (A : Finset ℤ) (a : ℤ) (ha : ∀ x ∈ A, a ≤ x) (r : ℕ) (b : Bool) :
    let S := A.image (fun x => (x-a).toNat)
    let N := fullCut S r
    (integerSums A r b).ncard = #(if b then distinct S r N else ordinary S r N) := by
  intro S N
  let f := fun x : ℤ => (x-a).toNat
  let g := fun x : ℕ => (x:ℤ)+a
  have inv (x) (hx : x ∈ A) : g (f x) = x := by
    have := ha x hx
    dsimp [g,f]; omega
  have gi : Function.Injective g := by intro x y e; dsimp [g] at e; omega
  let Y := if b then distinct S r N else ordinary S r N
  have mem (n : ℕ) : n ∈ Y ↔ ∃ s : Multiset ℕ, (∀ x ∈ s, x ∈ S) ∧
      s.card = r ∧ s.sum = n ∧ (b = true → s.Nodup) := by
    constructor
    · intro h
      cases b with
      | false =>
        obtain ⟨_,s,hs,hc,he⟩ := mem_filter.mp (show n ∈ ordinary S r N from h)
        exact ⟨s,hs,hc,he,by simp⟩
      | true =>
        obtain ⟨_,s,hs,hc,he⟩ := memDistinct.mp (show n ∈ distinct S r N from h)
        exact ⟨s.val,hs,hc,he,fun _ => s.nodup⟩
    · rintro ⟨s,hs,hc,rfl,hd⟩
      have lt := mem_range.mpr (fits S s hs hc.le)
      cases b with
      | false => exact mem_filter.mpr ⟨lt,s,hs,hc,rfl⟩
      | true => exact memDistinct.mpr ⟨lt,⟨s,hd rfl⟩,hs,hc,rfl⟩
  let F := fun x : ℕ => (x:ℤ)+r*a
  have eq : integerSums A r b = F '' (↑Y : Set ℕ) := by
    ext z
    constructor
    · rintro ⟨s,hs,hc,rfl,hd⟩
      have hc' : (s.map f).card = r := by rwa [Multiset.card_map]
      refine ⟨(s.map f).sum,(mem _).mpr ⟨s.map f,?_,hc',rfl,?_⟩,?_⟩
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
        exact mem_image_of_mem f (hs y hy)
      · intro hb
        apply Multiset.Nodup.map_on _ (hd hb)
        intro x hx y hy h
        rw [← inv x (hs x hx), ← inv y (hs y hy), h]
      · have em : (s.map f).map g = s := by
          rw [Multiset.map_map]
          exact (Multiset.map_congr rfl (g:=id) (fun x hx => inv x (hs x hx))).trans (Multiset.map_id _)
        dsimp only [F]
        rw [← hc',← shift_sum]
        exact congrArg Multiset.sum em
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨s,hs,hc,rfl,hd⟩ := (mem _).mp hn
      refine ⟨s.map g,?_,by rwa [Multiset.card_map],?_,fun h => (hd h).map gi⟩
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp (hs x hx)
        exact (inv z hz).symm ▸ hz
      · exact (shift_sum a s).trans (by rw [hc])
  rw [eq,Set.ncard_image_of_injective _ (show Function.Injective F by
    intro x y h; dsimp [F] at h; omega),Set.ncard_coe_finset]

theorem finite_integer_comparison (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, ∀ A : Finset ℤ, L ≤ #A →
    ((integerSums A r false).ncard:ℝ) ≤ ((D r:ℝ)+ε)*(integerSums A r true).ncard := by
  obtain ⟨L,hL⟩ := finite_nat r hr ε he
  refine ⟨L+1,fun A hA => ?_⟩
  have ne : A.Nonempty := card_pos.mp (by omega)
  let a := A.min' ne
  have ha : ∀ x ∈ A, a ≤ x := fun x hx => min'_le A x hx
  let S := A.image (fun x => (x-a).toNat)
  have hz : 0 ∈ S := mem_image.mpr ⟨a,min'_mem A ne,by simp⟩
  have sz : #S = #A := by
    apply card_image_of_injOn
    intro x hx y hy e
    have := ha x hx
    have := ha y hy
    dsimp at e; omega
  rw [shifted A a ha r false,shifted A a ha r true]
  exact hL S hz (by omega)
#print axioms finite_integer_comparison
end Support339
end

/-! ## Examples -/
section
open Filter Finset Topology
open scoped Classical
namespace Support339
lemma oneExact (r : ℕ) (hr : 2 ≤ r) :
    exactOrder (periodic r {1}) r ∧ ∀ N, ordinary (periodic r {1}) r N = range N := by
  have repAll (n : ℕ) : ∃ s, rep (periodic r {1}) r n s := by
    have mn := Nat.mod_lt n (by omega : 0 < r)
    refine ⟨(r*(n/r)) ::ₘ (Multiset.replicate (n%r) 1 + Multiset.replicate (r-1-n%r) 0),?_,?_,?_⟩
    · intro a ha
      simp only [Multiset.mem_cons,Multiset.mem_add,Multiset.mem_replicate] at ha
      rcases ha with rfl|⟨_,rfl⟩|⟨_,rfl⟩
      · exact Or.inr (dvd_mul_right _ _)
      · exact Or.inl (mem_singleton_self _)
      · exact Or.inr (dvd_zero _)
    · rw [Multiset.card_cons,Multiset.card_add,Multiset.card_replicate,Multiset.card_replicate]; omega
    · simpa [add_comm] using Nat.mod_add_div n r
  refine ⟨⟨Eventually.of_forall repAll,?_⟩,fun N => filter_true_of_mem (fun n _ => repAll n)⟩
  intro i hi hb
  obtain ⟨s,hs,hc,he⟩ := needCover (by omega : 0 < r) hb (r-1)
  have b := Multiset.sum_le_card_nsmul s 1 (fun a ha => (mem_singleton.mp (hs a ha)).le)
  rw [smul_eq_mul,mul_one] at b
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
  omega

lemma fill (r k : ℕ) (hr : 2 ≤ r) : ∀ᶠ n : ℕ in atTop,
    ∃ S : Finset ℕ, #S=k+1 ∧ (∀ x ∈ S, r ∣ x) ∧ S.val.sum = r*n := by
  let T := (range k).image (r*·)
  have size : #T=k := by
    rw [show T=(range k).image (r*·) from rfl,card_image_of_injective _ (mul_right_injective₀ (by omega)),card_range]
  have dv (x) (hx : x ∈ T) : r ∣ x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact dvd_mul_right _ _
  obtain ⟨a,ha⟩ := Multiset.dvd_sum (show ∀ x ∈ T.val, r ∣ x from dv)
  filter_upwards [eventually_ge_atTop (k+a)] with n hn
  have off : r*(n-a) ∉ T := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have : i=n-a := Nat.eq_of_mul_eq_mul_left (by omega) e
    have := mem_range.mp hi
    omega
  refine ⟨insert (r*(n-a)) T,by rw [card_insert_of_notMem off,size],?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|ht
    · exact dvd_mul_right _ _
    · exact dv x ht
  · rw [Finset.sum_val,sum_insert off,← Finset.sum_val,ha]
    change r*(n-a)+r*a=r*n
    rw [← mul_add,Nat.sub_add_cancel (by omega)]

lemma bothResidues (r : ℕ) (hr : 2 ≤ r) : ∃ K, ∀ n ≥ K, ∀ j < 2, ∀ N,
    r*n+j < N → r*n+j ∈ distinct (periodic r {1}) r N := by
  obtain ⟨K,h⟩ := eventually_atTop.mp ((fill r (r-1) hr).and (fill r (r-2) hr))
  refine ⟨K,fun n hn j hj N hN => mem_filter.mpr ⟨mem_range.mpr hN,?_⟩⟩
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · obtain ⟨S,hs,hd,he⟩ := (h n hn).1
    exact ⟨S,fun x hx => Or.inr (hd x hx),by omega,he⟩
  · obtain ⟨S,hs,hd,he⟩ := (h n hn).2
    have off : 1 ∉ S := fun hp => by have := Nat.le_of_dvd (by decide) (hd 1 hp); omega
    refine ⟨insert 1 S,?_,by rw [card_insert_of_notMem off]; omega,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|ht
      · exact Or.inl (mem_singleton_self _)
      · exact Or.inr (hd x ht)
    · rw [Finset.sum_val,sum_insert off,← Finset.sum_val,he]; exact add_comm _ _

theorem example_all (r : ℕ) (hr : 2 ≤ r) :
    exactOrder (periodic r {1}) r ∧ (∀ N, ordinary (periodic r {1}) r N = range N) ∧
    Tendsto (freq (distinct (periodic r {1}) r)) atTop (𝓝 (2/(r:ℝ))) := by
  obtain ⟨K,hK⟩ := bothResidues r hr
  have hp : 0 < r := by omega
  let R := distinct (periodic r {1}) r
  have lower (N : ℕ) : 2*(N/r-K) ≤ #(R N) := by
    rw [← card_range 2,← Nat.card_Ico,← card_product]
    apply card_le_card_of_injOn (fun w : ℕ × ℕ => r*w.2 + w.1)
    · rintro ⟨j,n⟩ h
      obtain ⟨hj,hn⟩ := mem_product.mp h
      obtain ⟨lo,hi⟩ := mem_Ico.mp hn
      apply hK n lo j (mem_range.mp hj)
      have hv : r*(n+1) ≤ r*(N/r) := Nat.mul_le_mul_left r hi
      rw [mul_add,mul_one] at hv
      have := Nat.mul_div_le N r
      have hj2 : j < 2 := mem_range.mp hj
      omega
    · rintro ⟨j,n⟩ h ⟨i,m⟩ h' (e : r*n+j=r*m+i)
      have hj := mem_range.mp (mem_product.mp h).1
      have hi := mem_range.mp (mem_product.mp h').1
      have eq := congrArg (· % r) e
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (show j < r by omega),Nat.mod_eq_of_lt (show i < r by omega)] at eq
      have hnm : n=m := Nat.eq_of_mul_eq_mul_left hp (by omega)
      exact Prod.ext eq hnm
  have rp : (0:ℝ)<r := by positivity
  refine ⟨(oneExact r hr).1,(oneExact r hr).2,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (2*(K+1:ℝ))).eventually (gt_mem_nhds he)] with N hn ht
  have h := (div_lt_iff₀ (by positivity : 0 < (N:ℝ))).mp ht
  have u : (#(R N):ℝ)*r ≤ 2*N+2*(r:ℝ) := by
    have aux := periodicCount hp {1} r N
    rw [card_singleton,pow_one] at aux
    exact_mod_cast (show #(R N)*r ≤ 2*N+2*r by
      apply (Nat.mul_le_mul_right r aux).trans
      nlinarith only [Nat.div_mul_le_self N r])
  have l : 2*(N:ℝ) ≤ #(R N)*(r:ℝ)+2*(K+1:ℝ)*r := by
    have hh : N < (N/r+1)*r := by
      rw [add_mul,one_mul,mul_comm (N/r)]
      have := Nat.mod_add_div N r
      have := Nat.mod_lt N hp
      omega
    exact_mod_cast (show 2*N ≤ #(R N)*r+2*(K+1)*r by
      nlinarith only [Nat.mul_le_mul_right r (show 2*(N/r) ≤ #(R N)+2*K by have := lower N; omega),hh])
  change dist ((#(R N):ℝ)/N) (2/(r:ℝ)) < ε
  rw [Real.dist_eq,abs_lt]
  have en := mul_lt_mul_of_pos_right h rp
  have kn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) rp.le
  constructor <;> field_simp <;> linarith
#print axioms example_all
end Support339

end

/-! ## Consequences -/
section
open Finset Filter Topology
namespace Support339

/-- An elementary estimate for every finite set of integers of size at least r.
    Taking m = 1 already gives a constant depending only on r. -/
theorem finite_factorial (A : Finset ℤ) (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hA : m+r-1 ≤ #A) :
    m^r * (integerSums A r false).ncard ≤
      (m+r-1)^r * r.factorial * (integerSums A r true).ncard := by
  have ne : A.Nonempty := card_pos.mp (by omega)
  let a := A.min' ne
  have ha : ∀ x ∈ A, a ≤ x := fun x hx => min'_le A x hx
  let S := A.image (fun x => (x-a).toNat)
  have sz : #S = #A := by
    apply card_image_of_injOn
    intro x hx y hy e
    have h1 := ha x hx
    have h2 := ha y hy
    dsimp at e; omega
  obtain ⟨U,hU,hu⟩ := Finset.exists_subset_card_eq (show m+r-1 ≤ #S by omega)
  let N := fullCut S r
  have raw := Averaged339.finite_general (↑S) r N m (S.sup id) U (by omega)
    (fun _ hx => hU hx) (fun _ hx => le_sup (f:=id) (hU hx))
  rw [cut_zero,cut_full,hu] at raw
  have inc : distinct S r (N+r*S.sup id) ⊆ distinct S r N := by
    intro n hn
    obtain ⟨_,s,h,hc,rfl⟩ := memDistinct.mp hn
    exact memDistinct.mpr ⟨mem_range.mpr (fits S s.val h hc.le),s,h,hc,rfl⟩
  rw [shifted A a ha r false,shifted A a ha r true]
  exact raw.trans (Nat.mul_le_mul_left _ (card_le_card inc))

theorem finite_all_sizes (A : Finset ℤ) (r : ℕ) (hr : 1 ≤ r) (h : r ≤ #A) :
    (integerSums A r false).ncard ≤ r^r * r.factorial * (integerSums A r true).ncard := by
  simpa [Nat.add_comm 1 r] using finite_factorial A r 1 hr le_rfl (by omega)

theorem example_upper {r : ℕ} (hr : 2 ≤ r) : c r ≤ 2/(r:ℝ) := by
  obtain ⟨h,_,t⟩ := example_all r hr
  exact (upper_c h).trans (le_of_eq t.liminf_eq)

theorem third_order : (1:ℝ)/3 ≤ c 3 ∧ c 3 ≤ 2/3 := by
  constructor
  · simpa [D,Nat.fib] using (lower_c_fib (by decide : 2 ≤ 3))
  · simpa using (example_upper (by decide : 2 ≤ 3))

noncomputable def rateBound (r : ℕ) : ℝ :=
  1024 * (r:ℝ) ^ ((5:ℝ)/2) / (2:ℝ)^r

lemma bound_square (r : ℕ) :
    (1024 * (r:ℝ)^((5:ℝ)/2))^2 = 1048576 * (r:ℝ)^5 := by
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem upper_explicit (r : ℕ) (hr : 10 ≤ r) : c r ≤ rateBound r := by
  unfold rateBound
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^r),mul_comm (c r)]
  have cn : 0 ≤ c r := le_trans (by positivity) (lower_c (by omega : 2 ≤ r))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [bound_square]
  exact upper_exponential r hr


lemma propagate {r p a b : ℕ} (hr : 10 ≤ r)
    (small : 11^p ≤ 4*10^p) (prev : a*r^p < b*4^r) :
    a*(r+1)^p < b*4^(r+1) := by
  have comp : (r+1)^p ≤ 4*r^p := by
    apply le_of_mul_le_mul_left _ (show 0 < 10^p by positivity)
    calc
      _ = (10*(r+1))^p := (mul_pow _ _ _).symm
      _ ≤ (11*r)^p := Nat.pow_le_pow_left (by omega) _
      _ = 11^p*r^p := mul_pow _ _ _
      _ ≤ 4*10^p*r^p := Nat.mul_le_mul_right _ small
      _ = _ := by ring
  exact (Nat.mul_le_mul_left a comp).trans_lt (by rw [pow_succ (4:ℕ)]; nlinarith)

lemma threshold_nat (r : ℕ) (hr : 10 ≤ r) :
    (1048576*r^5 < 1*4^r ↔ 21 ≤ r) ∧ (1048576*r^7 < 4*4^r ↔ 26 ≤ r) := by
  constructor
  · by_cases h : 21 ≤ r
    · refine iff_of_true ?_ h
      induction r, h using Nat.le_induction with
      | base => decide
      | succ n hn ih => exact propagate (by omega) (by decide) (ih (by omega))
    · have t : ∀ n : Fin 21, 10 ≤ n.val → ¬1048576*n.val^5 < 1*4^n.val := by decide
      exact iff_of_false (t ⟨r,by omega⟩ hr) h
  · by_cases h : 26 ≤ r
    · refine iff_of_true ?_ h
      induction r, h using Nat.le_induction with
      | base => decide
      | succ n hn ih => exact propagate (by omega) (by decide) (ih (by omega))
    · have t : ∀ n : Fin 26, 10 ≤ n.val → ¬1048576*n.val^7 < 4*4^n.val := by decide
      exact iff_of_false (t ⟨r,by omega⟩ hr) h

theorem thresholds (r : ℕ) (hr : 10 ≤ r) :
    (rateBound r < 1 ↔ 21 ≤ r) ∧ (rateBound r < 2/(r:ℝ) ↔ 26 ≤ r) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have eq : ((2:ℝ)^r)^2 = (4:ℝ)^r := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [← (threshold_nat r hr).1, ← (threshold_nat r hr).2]
  unfold rateBound
  constructor
  · rw [div_lt_iff₀ (by positivity),one_mul,
      ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0),
      bound_square,eq,one_mul]
    norm_cast
  · rw [div_lt_div_iff₀ (by positivity) hr',
      ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0),
      mul_pow, bound_square, mul_pow,eq,show (2:ℝ)^2 = 4 by norm_num,
      show (1048576:ℝ)*r^5*r^2 = 1048576*(r:ℝ)^7 by ring]
    norm_cast
#print axioms thresholds

end Support339
end

/-! ## Model -/
section
open Finset Filter
open scoped Classical
namespace Support339
variable {G : Type*} [AddCommGroup G]

/-- The two full sumsets. A multiset records exactly r terms, and true forbids repetitions. -/
def groupSums (A : Finset G) (r : ℕ) (b : Bool) : Set G :=
  {n | ∃ s : Multiset G, (∀ x ∈ s, x ∈ A) ∧ s.card = r ∧ s.sum = n ∧ (b = true → s.Nodup)}

lemma sums_finite (A : Finset G) (r : ℕ) (b : Bool) : (groupSums A r b).Finite := by
  induction r with
  | zero =>
    apply (Set.finite_singleton (0:G)).subset
    rintro _ ⟨s,_,hc,rfl,_⟩
    simp [Multiset.card_eq_zero.mp hc]
  | succ r ih =>
    apply (Set.Finite.image2 (· + ·) A.finite_toSet ih).subset
    rintro _ ⟨s,ha,hc,rfl,hd⟩
    obtain ⟨x,t,he,ht⟩ := Multiset.card_eq_succ_iff.mp hc
    subst s
    refine ⟨x,ha x (by simp),t.sum,⟨t,fun y hy => ha y (by simp [hy]),?_,rfl,?_⟩,by simp⟩
    · exact ht
    · exact fun e => (Multiset.nodup_cons.mp (hd e)).2

/-- Avoiding simultaneous zeroes takes only a finite sequence of linear choices. -/
lemma separate {P : Type*} [AddCommGroup P] [Module.Free ℤ P]
    (S : Finset P) : ∃ f : P →ₗ[ℤ] ℤ, ∀ x ∈ S, x ≠ 0 → f x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hx : f x = 0 ∧ x ≠ 0
    · let B := Module.Free.chooseBasis ℤ P
      have ex : ∃ i, B.repr x i ≠ 0 := by
        by_contra! h
        apply hx.2
        apply B.repr.injective
        ext i
        simp [h]
      obtain ⟨i,hi⟩ := ex
      let g := B.coord i
      have h : ∀ᶠ n : ℤ in atTop, ∀ y ∈ S, y ≠ 0 → n * f y + g y ≠ 0 := by
        apply (eventually_all_finset S).mpr
        intro y hy
        by_cases ey : y = 0
        · exact Eventually.of_forall (by simp [ey])
        by_cases hz : ∃ a : ℤ, a * f y + g y = 0
        · obtain ⟨a,ha⟩ := hz
          filter_upwards [eventually_ne_atTop a] with n hn
          intro _ he
          exact hn (mul_right_cancel₀ (hf y hy ey) (add_right_cancel (he.trans ha.symm)))
        · push Not at hz
          exact Eventually.of_forall fun n _ => hz n
      obtain ⟨n,hn⟩ := h.exists
      refine ⟨n • f + g,?_⟩
      intro y hy ey
      rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      rcases mem_insert.mp hy with rfl|hys
      · rw [hx.1,mul_zero,zero_add]
        exact hi
      · exact hn y hys ey
    · refine ⟨f,fun y hy ey => ?_⟩
      rcases mem_insert.mp hy with rfl|hys
      · exact fun h => hx ⟨h,ey⟩
      · exact hf y hys ey

lemma model_map [HasUniqueDiv G] (T : Finset G) :
    ∃ f : G → ℤ, Set.InjOn f (↑T : Set G) ∧
      ∀ s : Multiset G, (∀ x ∈ s, x ∈ T) → f s.sum = (s.map f).sum := by
  let P := Submodule.span ℤ (↑T : Set G)
  have fp : Module.Finite ℤ P := Module.Finite.span_of_finite ℤ T.finite_toSet
  let v (x : G) : P := if h : x ∈ P then ⟨x,h⟩ else 0
  have vx (x : G) (h : x ∈ P) : (v x : G) = x := by simp [v,h]
  have incl (x : G) (h : x ∈ T) : x ∈ P := Submodule.subset_span h
  obtain ⟨L,hL⟩ := separate ((T ×ˢ T).image fun z => v z.1 - v z.2)
  refine ⟨fun x => L (v x),?_,?_⟩
  · intro x hx y hy e
    have eq : v x = v y := by
      by_contra ne
      exact hL _ (mem_image_of_mem (fun z : G × G => v z.1 - v z.2)
        (mem_product.mpr ⟨hx,hy⟩ : (x,y) ∈ T ×ˢ T)) (sub_ne_zero.mpr ne)
          (by rw [map_sub]; exact sub_eq_zero.mpr e)
    exact (vx x (incl x hx)).symm.trans ((congrArg Subtype.val eq).trans (vx y (incl y hy)))
  · intro s hs
    have hsum : s.sum ∈ P ∧ v s.sum = (s.map v).sum := by
      induction s using Multiset.induction_on with
      | empty => simp [v]
      | @cons x t ih =>
        obtain ⟨ht,he⟩ := ih (fun a ha => hs a (by simp [ha]))
        have h := incl x (hs x (by simp))
        rw [Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,← he]
        refine ⟨P.add_mem h ht,Subtype.ext ?_⟩
        change (v (x+t.sum) : G) = (v x : G) + (v t.sum : G)
        rw [vx _ (P.add_mem h ht),vx x h,vx _ ht]
    change L (v s.sum) = _
    rw [hsum.2,map_multiset_sum,Multiset.map_map]
    rfl

/-- One integer model preserves the original set and both exact-length sumsets. -/
theorem integer_model [HasUniqueDiv G] (A : Finset G) (r : ℕ) :
    ∃ B : Finset ℤ, #B = #A ∧ ∀ b, (integerSums B r b).ncard = (groupSums A r b).ncard := by
  obtain ⟨T,hT⟩ := (A.finite_toSet.union (sums_finite A r false)).exists_finset_coe
  obtain ⟨f,inj,add⟩ := model_map T
  have sub : (↑A : Set G) ⊆ ↑T := by rw [hT]; exact Set.subset_union_left
  have fi := inj.mono sub
  refine ⟨A.image f,card_image_of_injOn fi,fun b => ?_⟩
  have sub' : groupSums A r b ⊆ (↑T : Set G) := by
    rw [hT]
    rintro _ ⟨s,hs,hc,rfl,_⟩
    exact Or.inr ⟨s,hs,hc,rfl,by simp⟩
  have eq : integerSums (A.image f) r b = f '' groupSums A r b := by
    ext n
    constructor
    · rintro ⟨s,hs,hc,rfl,hd⟩
      let g := Function.invFunOn f (↑A : Set G)
      have rev (x) (hx : x ∈ s) : g x ∈ A ∧ f (g x) = x := by
        obtain ⟨y,hy,rfl⟩ := mem_image.mp (hs x hx)
        have e : g (f y) = y := fi.leftInvOn_invFunOn hy
        rw [e]; exact ⟨hy,rfl⟩
      have ha (x) (hx : x ∈ s.map g) : x ∈ A := by
        obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
        exact (rev y hy).1
      have back : (s.map g).map f = s := by
        rw [Multiset.map_map]
        exact (Multiset.map_congr rfl (g:=id) (fun x hx => (rev x hx).2)).trans (Multiset.map_id _)
      refine ⟨(s.map g).sum,⟨s.map g,ha,by rwa [Multiset.card_map],rfl,fun e => ?_⟩,?_⟩
      · apply Multiset.Nodup.of_map f
        rw [back]; exact hd e
      · rw [add _ (fun x hx => sub (ha x hx)),back]
    · rintro ⟨_,⟨s,hs,hc,rfl,hd⟩,rfl⟩
      refine ⟨s.map f,?_,by rwa [Multiset.card_map],(add s (fun x hx => sub (hs x hx))).symm,?_⟩
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
        exact mem_image_of_mem f (hs y hy)
      · exact fun e => (hd e).map_on (fun x hx y hy => fi (hs x hx) (hs y hy))
  rw [eq,(inj.mono sub').ncard_image]
#print axioms integer_model
end Support339
end

/-! ## Growth -/
section
open Finset Filter Topology
open scoped Classical
namespace Support339

namespace Blocks
abbrev V (r : ℕ) := ℤ × (Fin r → ℤ)
def axis (r t : ℕ) : V r := (t,0)
def spike {r : ℕ} (i : Fin r) : V r := (0,fun j => if i = j then 1 else 0)
def tips (r : ℕ) := (univ : Finset (Fin r)).image spike
def block (r n : ℕ) := (range n).image (axis r) ∪ tips r

lemma size (r n : ℕ) : n ≤ #(block r n) := by
  have inj : Function.Injective (axis r) := by
    intro a b eq
    simpa [axis] using congrArg Prod.fst eq
  have h := card_le_card (subset_union_left (s₁:=(range n).image (axis r)) (s₂:=tips r))
  rwa [card_image_of_injective _ inj, card_range] at h

lemma coords {r : ℕ} (s : Multiset (Fin r)) :
    (s.map spike).sum = ((0:ℤ),fun i => (s.count i:ℤ)) := by
  induction s using Multiset.induction_on with
  | empty => simp; rfl
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    refine Prod.ext (by simp [spike]) ?_
    funext i
    by_cases h : a = i
    · subst a
      simp [spike,add_comm]
    · simp [spike,h,Ne.symm h]

lemma many (r n : ℕ) (hr : 2 ≤ r) :
    n * (r-1).centralBinom ≤ (groupSums (block r n) r false).ncard := by
  let W := Sym (Fin r) (r-1)
  let f (p : ℕ × W) := axis r p.1 + ((p.2 : Multiset (Fin r)).map spike).sum
  have inj : Function.Injective f := by
    rintro ⟨a,s⟩ ⟨b,t⟩ h
    change axis r a + _ = axis r b + _ at h
    rw [coords,coords] at h
    refine Prod.ext ?_ ?_
    · simpa [axis] using congrArg Prod.fst h
    · apply Sym.ext
      apply Multiset.ext.mpr
      intro i
      simpa [axis] using congrArg (fun x : V r => x.2 i) h
  let P := range n ×ˢ (univ : Finset W)
  have sub : (↑(P.image f) : Set (V r)) ⊆ groupSums (block r n) r false := by
    intro x hx
    obtain ⟨⟨a,s⟩,hp,rfl⟩ := mem_image.mp hx
    refine ⟨axis r a ::ₘ (s : Multiset (Fin r)).map spike,?_,?_,by rw [Multiset.sum_cons],by simp⟩
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl|hy
      · exact mem_union_left _ (mem_image_of_mem _ (mem_product.mp hp).1)
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hy
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    · rw [Multiset.card_cons,Multiset.card_map,Sym.card_coe]; omega
  have h := Set.ncard_le_ncard sub (sums_finite _ _ _)
  rw [Set.ncard_coe_finset,card_image_of_injective _ inj] at h
  unfold P W at h
  rw [card_product,card_range,card_univ,Sym.card_sym_eq_choose,Fintype.card_fin,
    show r+(r-1)-1=2*(r-1) by omega] at h
  exact h

lemma few (r n : ℕ) (hr : 2 ≤ r) (hn : 0 < n) :
    (groupSums (block r n) r true).ncard ≤ r*n*2^r := by
  let F (p : ℕ × Finset (V r)) := axis r p.1 + p.2.sum id
  let P := range (r*n) ×ˢ (tips r).powerset
  have sub : groupSums (block r n) r true ⊆ (↑(P.image F) : Set (V r)) := by
    rintro _ ⟨s,hs,hc,rfl,hd⟩
    let S : Finset (V r) := ⟨s,hd rfl⟩
    let T := S ∩ tips r
    let U := S \ T
    have mem (x : V r) (hx : x ∈ U) : x ∈ (range n).image (axis r) := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (hs x a)).resolve_right (fun h => b (mem_inter.mpr ⟨a,h⟩))
    have hu : #U ≤ r := (card_le_card (sdiff_subset : U ⊆ S)).trans hc.le
    let g (x : V r) := x.1.toNat
    let t := U.sum g
    have ht : t < r*n := by
      have b : t ≤ ∑ _x ∈ U, (n-1) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem _ hx)
        simpa [g,axis] using Nat.le_sub_one_of_lt (mem_range.mp hi)
      rw [sum_const,smul_eq_mul] at b
      exact lt_of_le_of_lt (b.trans (Nat.mul_le_mul_right _ hu))
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    have eq : axis r t = U.sum id := by
      calc
        _ = ∑ x ∈ U, axis r (g x) := by
          refine Prod.ext ?_ ?_
          · simp [Prod.fst_sum,axis,t]
          · simp [Prod.snd_sum,axis]
        _ = _ := by
          apply sum_congr rfl
          intro x hx
          obtain ⟨i,_,rfl⟩ := mem_image.mp (mem _ hx)
          simp [g,axis]
    refine mem_image.mpr ⟨(t,T),mem_product.mpr ⟨mem_range.mpr ht,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    change axis r t + T.sum id = S.val.sum
    rw [eq,Finset.sum_val]
    exact sum_sdiff (inter_subset_left : T ⊆ S)
  have h := Set.ncard_le_ncard sub (P.image F).finite_toSet
  rw [Set.ncard_coe_finset] at h
  refine h.trans (card_image_le.trans ?_)
  unfold P
  rw [card_product,card_range,card_powerset]
  have ht : #(tips r) ≤ r := card_image_le.trans (by simp)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht)
end Blocks

/-- The finite comparison constant, with the size threshold allowed to
depend on the real bound. Integer models give the same constant in all
torsion-free abelian groups taken together. -/
def admissible (r : ℕ) : Set ℝ :=
  {C | 0 ≤ C ∧ ∃ L : ℕ, ∀ A : Finset ℤ, L ≤ #A →
     ((integerSums A r false).ncard:ℝ) ≤ C * (integerSums A r true).ncard}

noncomputable def finiteConstant (r : ℕ) := sInf (admissible r)

theorem block_example (r n : ℕ) (hr : 2 ≤ r) (hn : 0 < n) :
    ∃ A : Finset ℤ, n ≤ #A ∧
      n * (r-1).centralBinom ≤ (integerSums A r false).ncard ∧
      (integerSums A r true).ncard ≤ r*n*2^r := by
  obtain ⟨A,hA,h⟩ := integer_model (Blocks.block r n) r
  refine ⟨A,?_,?_⟩
  · rw [hA]; exact Blocks.size r n
  rw [h false,h true]
  exact ⟨Blocks.many r n hr,Blocks.few r n hr hn⟩

theorem finite_bounds (r : ℕ) (hr : 2 ≤ r) :
    ((r-1).centralBinom:ℝ) / ((r:ℝ)*2^r) ≤ finiteConstant r ∧ finiteConstant r ≤ D r := by
  have adm (ε : ℝ) (he : 0 < ε) : (D r:ℝ)+ε ∈ admissible r :=
    ⟨by positivity,finite_integer_comparison r hr ε he⟩
  constructor
  · refine le_csInf ⟨_,adm 1 one_pos⟩ ?_
    rintro C ⟨hc,L,hL⟩
    let n := L+1
    obtain ⟨A,ha,hb,hd⟩ := block_example r n hr (by unfold n; omega)
    have hh := hL A (by unfold n at ha; omega)
    have h1 : (n:ℝ)*(r-1).centralBinom ≤ (integerSums A r false).ncard := by exact_mod_cast hb
    have h2 : ((integerSums A r true).ncard:ℝ) ≤ (r:ℝ)*n*2^r := by exact_mod_cast hd
    have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by unfold n; positivity)
    exact (h1.trans (hh.trans (mul_le_mul_of_nonneg_left h2 hc))).trans_eq (by ring)
  · apply le_of_forall_pos_le_add
    intro ε he
    exact csInf_le ⟨0,fun _ h => h.1⟩ (adm ε he)

lemma finite_pos (r : ℕ) (hr : 2 ≤ r) : 0 < finiteConstant r := by
  have p : (0:ℝ) < (r-1).centralBinom := by exact_mod_cast Nat.centralBinom_pos _
  have q : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  exact lt_of_lt_of_le (by positivity) (finite_bounds r hr).1

theorem finite_polynomial (r : ℕ) (hr : 2 ≤ r) :
    (4:ℝ)^r ≤ 64 * (r:ℝ)^3 * (finiteConstant r)^2 := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let B : ℝ := (r-1).centralBinom
  have bound : B ≤ finiteConstant r * (r * (2:ℝ)^r) :=
    (div_le_iff₀ (by positivity)).mp (finite_bounds r hr).1
  have mid : ((4:ℝ)^(r-1))^2 ≤ 4*r*B^2 := by
    unfold B
    exact_mod_cast (middle_sq (r-1) (by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le r 1)))
  apply le_of_mul_le_mul_right _ (show 0 < (4:ℝ)^r by positivity)
  calc
    _ = 16 * ((4:ℝ)^(r-1))^2 := by
      rw [← sq,show (4:ℝ)^r = 4^(r-1)*4 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]]
      ring
    _ ≤ 16*(4*r*B^2) := by gcongr
    _ ≤ 16*(4*r*(finiteConstant r * (r * (2:ℝ)^r))^2) := by
      have : 0 ≤ B := by unfold B; positivity
      gcongr
    _ = _ := by
      rw [show (4:ℝ)^r = ((2:ℝ)^r)^2 by rw [← pow_mul,mul_comm r,pow_mul]; norm_num]
      ring

theorem finite_rate :
    Tendsto (fun r : ℕ => (finiteConstant r)^((r:ℝ)⁻¹)) atTop (𝓝 (2:ℝ)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb => ?_⟩
  · by_cases bp : 0 < b
    · have big : 1 < 4 / b^2 := by rw [one_lt_div (by positivity)]; nlinarith
      have tend := tendsto_pow_const_div_const_pow_of_one_lt 3 big
      filter_upwards [eventually_ge_atTop 2,tend.eventually
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with r hr hy
      have cp := finite_pos r hr
      have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
      have h := (div_lt_iff₀ (by positivity : 0 < (4 / b^2)^r)).mp hy
      rw [div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity),← pow_mul,
        mul_comm 2 r,pow_mul] at h
      have hl : b^r < finiteConstant r := by
        by_contra! hle
        have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le hle 2)
          (by positivity : (0:ℝ) ≤ 64 * (r:ℝ)^3)
        linarith only [h,hh,finite_polynomial r hr]
      have hl' := Real.rpow_lt_rpow (by positivity) hl (by positivity : 0 < (r:ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast bp.le (by omega)] at hl'
    · filter_upwards [eventually_ge_atTop 2] with r hr
      exact lt_of_le_of_lt (le_of_not_gt bp) (Real.rpow_pos_of_pos (finite_pos r hr) _)
  · filter_upwards [eventually_ge_atTop 2] with r hr
    have up : finiteConstant r ≤ (2:ℝ)^r := by
      refine (finite_bounds r hr).2.trans ?_
      exact_mod_cast (Nat.sub_le (2^(r-1)) (Nat.fib (r-1))).trans
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1))
    have hu := Real.rpow_le_rpow (finite_pos r hr).le up (by positivity : 0 ≤ (r:ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by norm_num) (by omega)] at hu
    exact hu.trans_lt hb

end Support339
end

/-! ## Verified339 -/
section

/-! Public statements in manuscript order. Nonnegative integers include zero.
Theorem 2 chooses the threshold before the ambient group. HasUniqueDiv
means that multiplication by each positive integer is injective. Each representation has
exactly r summands. In groupSums and integerSums, true requires all summands to be distinct. -/
open Finset Filter Topology
namespace Support339

theorem theorem_one (A : Set ℕ) (hi : A.Infinite) (r : ℕ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      (#(ordinary A r N) : ℝ) ≤ ((r.factorial:ℝ)+ε) * #(distinct A r N)) ∧
    liminf (freq (ordinary A r)) atTop ≤ (r.factorial:ℝ) * liminf (freq (distinct A r)) atTop ∧
    limsup (freq (ordinary A r)) atTop ≤ (r.factorial:ℝ) * limsup (freq (distinct A r)) atTop :=
  ⟨factorial_bound A hi r, factorial_densities A hi r⟩

universe u

/-- A single threshold works in every torsion-free abelian group. -/
theorem theorem_two (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, ∀ (G : Type u) [AddCommGroup G] [HasUniqueDiv G] (A : Finset G), L ≤ #A →
      ((groupSums A r false).ncard:ℝ) ≤
        (((2^(r-1)-Nat.fib (r-1) : ℕ):ℝ)+ε)*(groupSums A r true).ncard := by
  obtain ⟨L,hL⟩ := finite_integer_comparison r hr ε he
  refine ⟨L,?_⟩
  intro G _ _ A hA
  obtain ⟨B,hB,hs⟩ := integer_model A r
  rw [← hs false,← hs true]
  exact hL B (hB.symm ▸ hA)

/-- The bound before sending the size to infinity is uniform in the group too. -/
theorem group_estimate (r m : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℕ, ∀ (G : Type u) [AddCommGroup G] [HasUniqueDiv G] (A : Finset G), r ≤ #A →
      (m:ℝ) * (groupSums A r false).ncard ≤
        D r * ((m:ℝ) * rho #A r * (groupSums A r true).ncard) +
          Nat.fib (r-1) * (((groupSums A r false).ncard:ℝ) + C) := by
  obtain ⟨C,hC⟩ := product_estimate r m hr
  refine ⟨C,?_⟩
  intro G _ _ A hA
  obtain ⟨B,hB,hs⟩ := integer_model A r
  have ne : B.Nonempty := card_pos.mp (by omega)
  let a := B.min' ne
  have ha : ∀ x ∈ B, a ≤ x := fun x hx => min'_le B x hx
  let S := B.image (fun x => (x-a).toNat)
  have hz : 0 ∈ S := mem_image.mpr ⟨a,min'_mem B ne,by simp⟩
  have sz : #S = #A := by
    rw [← hB]
    apply card_image_of_injOn
    intro x hx y hy e
    have hx' := ha x hx
    have hy' := ha y hy
    dsimp at e; omega
  rw [← hs false,← hs true,shifted B a ha r false,shifted B a ha r true,← sz]
  exact hC S hz (by omega)

/-- The elementary uniform estimate holds at every size, including |A|=r. -/
theorem group_factorial {G : Type u} [AddCommGroup G] [HasUniqueDiv G] (A : Finset G)
    (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (hA : m+r-1 ≤ #A) :
    m^r * (groupSums A r false).ncard ≤
      (m+r-1)^r * r.factorial * (groupSums A r true).ncard := by
  obtain ⟨B,hB,hs⟩ := integer_model A r
  rw [← hs false,← hs true]
  exact finite_factorial B r m hr hm (by omega)

/-- The optimal asymptotic comparison constant for finite sets has exponential base two. -/
theorem theorem_three :
    (∀ r : ℕ, 2 ≤ r →
      ((r-1).centralBinom:ℝ) / ((r:ℝ)*2^r) ≤ finiteConstant r ∧ finiteConstant r ≤ D r) ∧
    Tendsto (fun r : ℕ => (finiteConstant r)^((r:ℝ)⁻¹)) atTop (𝓝 (2:ℝ)) :=
  ⟨finite_bounds,finite_rate⟩

theorem theorem_four (A : Set ℕ) (hi : A.Infinite) {r : ℕ} (hr : 2 ≤ r) :
    (∀ᶠ N in atTop, 0 < #(distinct A r N)) ∧
    limsup (fun N => (#(ordinary A r N) : ℝ) / #(distinct A r N)) atTop ≤
      ((2^(r-1)-Nat.fib (r-1) : ℕ):ℝ) ∧
    liminf (freq (ordinary A r)) atTop ≤ D r * liminf (freq (distinct A r)) atTop ∧
    limsup (freq (ordinary A r)) atTop ≤ D r * limsup (freq (distinct A r)) atTop :=
  ⟨(fibonacci_ratio A hi hr).1,(fibonacci_ratio A hi hr).2,fib_densities A hi hr⟩

theorem theorem_five :
    (∀ r : ℕ, 2 ≤ r → 1/((2^(r-1)-Nat.fib (r-1) : ℕ):ℝ) ≤ c r) ∧
    (∀ r : ℕ, 10 ≤ r → c r ≤ 1024 * (r:ℝ)^((5:ℝ)/2) / (2:ℝ)^r) ∧
    Tendsto (fun r : ℕ => (c r)^((r:ℝ)⁻¹)) atTop (𝓝 (1/2:ℝ)) :=
  ⟨fun _ hr => lower_c_fib hr,upper_explicit,optimal_exponential_rate⟩

#print axioms theorem_one
#print axioms factorial_basis
#print axioms finite_factorial
#print axioms finite_all_sizes
#print axioms theorem_two
#print axioms order_two
#print axioms example_all
#print axioms full_padding
#print axioms padding_product
#print axioms rho_limit
#print axioms rho_first_order
#print axioms product_estimate
#print axioms integer_model
#print axioms group_estimate
#print axioms group_factorial
#print axioms block_example
#print axioms finite_bounds
#print axioms finite_polynomial
#print axioms finite_rate
#print axioms theorem_three
#print axioms finite_integer_comparison
#print axioms fibonacci_comparison
#print axioms fib_densities
#print axioms theorem_four
#print axioms theorem_five
#print axioms optimal_exponential_rate
#print axioms third_order
#print axioms thresholds
end Support339
end
