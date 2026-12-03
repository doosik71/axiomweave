"""Inductive datatype libraries of fragment L5 (M14c): `Option`, `Sum`, `Prod`, `List`."""

from axiomweave.lib.data.list import List, list_thy
from axiomweave.lib.data.option import Option, option
from axiomweave.lib.data.prod import Prod, prod
from axiomweave.lib.data.sum import Sum, sum_thy

__all__ = ["List", "Option", "Prod", "Sum", "list_thy", "option", "prod", "sum_thy"]
