from typing import Annotated

from pydantic import ConfigDict, Field, validate_call


@validate_call(config=ConfigDict(strict=True), validate_return=True)
def take_one(quantity: Annotated[int, Field(gt=0)]) -> Annotated[int, Field(ge=0)]:
    return quantity - 1
